"""Reproduce disabled extension packages from the reviewer source ZIP."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[2]
FLAGS = {}
TOOLS = {"node": "v24.14.0", "npm": "11.9.0", "rustc": "rustc 1.98.1", "wasm-bindgen": "wasm-bindgen 0.2.130"}


def capture(*cmd):
    return subprocess.check_output(cmd, cwd=ROOT, text=True).strip()


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def version_of(app):
    lock = json.loads((app / "package-lock.json").read_text())
    version = json.loads((app / "extension/manifest.json").read_text())["version"]
    check(re.fullmatch(r"(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)", version)
          and version != "0.0.0" and max(map(int, version.split("."))) <= 65535, "Invalid store version")
    check(version == json.loads((app / "package.json").read_text())["version"]
          == lock["version"] == lock["packages"][""]["version"], "Extension and npm versions differ")
    return version


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate(path, version, commit, firefox):
    with zipfile.ZipFile(path) as archive:
        files = archive.namelist()
        check(len(files) == len(set(files)) and not any(f.endswith(".map") for f in files),
              f"Duplicate files or source maps in {path.name}")
        check({"index.html", "background.js"}.issubset(files),
              f"Missing extension files in {path.name}")
        check(not {"inpage.js", "content.js"}.intersection(files)
              and not any("worker" in f.lower() or f.endswith(".wasm") for f in files),
              "Disabled package includes a provider or signer")
        check(json.loads(archive.read("networks.json")) == {"ids": [], "mainnets": [], "testnets": []},
              "Expected a disabled package with no networks")
        m = json.loads(archive.read("manifest.json"))
        check(m["version"] == version and m["manifest_version"] == 3 and "key" not in m and "content_scripts" not in m,
              f"Wrong manifest in {path.name}")
        check(m.get("description") == "Wallet access is unavailable in this build. Public networks are disabled.",
              "The package must describe disabled wallet access")
        if firefox:
            check(m["browser_specific_settings"]["gecko"]["id"] == "winterlock@citizentech.de"
                  and m["browser_specific_settings"]["gecko"].get("data_collection_permissions") == {"required": ["none"]}
                  and m["sidebar_action"]["default_panel"] == "index.html"
                  and m["background"] == {"scripts": ["background.js"]}
                  and not {"version_name", "side_panel", "minimum_chrome_version"}.intersection(m),
                  "Wrong Firefox manifest")
        else:
            check(m["version_name"] == f"{version} ({commit[:12]})"
                  and m["side_panel"]["default_path"] == "index.html"
                  and m["background"] == {"service_worker": "background.js"}, "Wrong Chromium manifest")
        return {name: hashlib.sha256(archive.read(name)).digest() for name in files if name != "manifest.json"}


def build(app):
    # Exclude inherited Vite flags, local RPC overrides, CI tokens and shared target directories.
    env = {k: os.environ[k] for k in ("PATH", "HOME", "CARGO_HOME", "RUSTUP_HOME") if k in os.environ}
    for cmd in (["npm", "ci", "--no-audit", "--no-fund", "--prefer-offline"], ["npm", "run", "extension:zip"]):
        subprocess.run(cmd, cwd=app, env={**env, **FLAGS}, check=True)
    return app / "release-extension"


def prepare(out, expected):
    check(not out.exists(), f"Choose a new directory, {out} exists")
    check(not capture("git", "status", "--porcelain", "--untracked-files=no", "--ignore-submodules=untracked"),
          "Commit tracked changes before building")
    commit = capture("git", "rev-parse", "HEAD")
    version = version_of(ROOT / "app")
    check(expected is None or expected == version, f"Committed version is {version}")
    base = f"winterlock-extension-{version}"
    names = [f"{base}{suffix}.zip" for suffix in ("", "-store", "-firefox")]
    tools = {name: capture(name, "--version") for name in TOOLS}
    for name, want in TOOLS.items():
        check(tools[name].split(" (")[0] == want, f"Need {want} for {name}, found {tools[name]}")

    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as stage:
        packages = Path(stage) / "packages"
        packages.mkdir()
        source = packages / f"{base}-source.zip"
        prefix = f"winterlock-{version}"
        subprocess.run(["git", "archive", "--format=zip", f"--prefix={prefix}/", "-o", source, commit],
                       cwd=ROOT, check=True)
        # Keep only one node_modules and target directory on disk at a time.
        with tempfile.TemporaryDirectory() as work:
            subprocess.run(["git", "clone", "--quiet", "--no-checkout", "--local", ROOT, work], check=True)
            subprocess.run(["git", "checkout", "--quiet", "--detach", commit], cwd=work, check=True)
            app = Path(work) / "app"
            store = app / "extension/store"
            notes = store / "notes" / f"{version}.md"
            check(notes.read_text().strip(), "Missing release notes")
            shutil.copyfile(notes, packages / "RELEASE-NOTES.md")
            for name in ("README.md", "FIREFOX.md"):
                shutil.copyfile(store / name, packages / ("CHROME.md" if name == "README.md" else name))
            warnlist = json.loads((app / "src/data/phishdestroy.json").read_text())
            built = build(app)
            for name in names:
                shutil.copyfile(built / name, packages / name)
        chrome = validate(packages / names[1], version, commit, False)
        firefox = validate(packages / names[2], version, commit, True)
        check(chrome == firefox, "Store payloads differ outside manifest.json")
        with tempfile.TemporaryDirectory() as work:
            # unzip restores Git's executable bits, including scripts/build-wasm.sh.
            subprocess.run(["unzip", "-q", source, "-d", work], check=True)
            rebuilt = build(Path(work) / prefix / "app")
            for name in names:
                check(digest(packages / name) == digest(rebuilt / name), f"Source rebuild differs for {name}")
        record = {"version": version, "commit": commit, "tools": tools, "environment": FLAGS,
                  "networks": [], "warningListDate": warnlist["date"],
                  "chrome": names[1], "firefox": names[2], "firefoxSource": source.name, "local": names[0]}
        (packages / "build.json").write_text(json.dumps(record, indent=2) + "\n")
        sums = "".join(f"{digest(p)}  {p.name}\n" for p in sorted(packages.iterdir()))
        (packages / "SHA256SUMS").write_text(sums)
        packages.rename(out)
    print(f"Reproduced {version} at {commit}. Warning list from {warnlist['date']}.\n{sums}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--version", help="Require this version in the manifest and npm files")
    args = parser.parse_args()
    prepare(args.output.resolve(), args.version)
