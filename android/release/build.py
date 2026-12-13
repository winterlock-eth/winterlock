#!/usr/bin/env python3
"""Build a committed revision in a fresh source directory. No signing material needed."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOLS = json.loads((HERE / "toolchain.json").read_text())
PACKAGES = {"admin": "eth.winterlock.admin", "testnet": "eth.winterlock.admin.testnet"}
ABIS = {"arm64-v8a", "armeabi-v7a", "x86_64"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(*cmd):
    return subprocess.check_output(cmd, cwd=ROOT, text=True).strip()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def prop(path, key):
    for line in path.read_text().splitlines():
        name, sep, value = line.partition("=")
        if sep and name.strip() == key:
            return value.strip().strip('"')
    raise SystemExit(f"Missing {key} in {path}")


def environment():
    t = TOOLS
    java = Path(os.environ["JAVA_HOME"]).resolve()
    sdk = Path(os.environ["ANDROID_HOME"]).resolve()
    checks = [
        ("host", platform.system() + " " + platform.machine()),
        ("jdk", prop(java / "release", "JAVA_RUNTIME_VERSION")),
        ("vendor", prop(java / "release", "IMPLEMENTOR")),
        ("platformRevision", prop(sdk / "platforms" / t["platform"] / "source.properties", "Pkg.Revision")),
        ("buildTools", prop(sdk / "build-tools" / t["buildTools"] / "source.properties", "Pkg.Revision")),
        ("ndk", prop(sdk / "ndk" / t["ndk"] / "source.properties", "Pkg.Revision")),
        ("rust", read("rustc", "-V").split()[1]),
    ]
    for key, actual in checks:
        require(t[key] == actual, f"{key}: expected {t[key]}, found {actual}")
    require(read("cargo", "-V").split()[1] == t["rust"], "Cargo version differs from rustc")
    for target in t["targets"]:
        libs = Path(read("rustc", "--print", "target-libdir", "--target", target))
        require(any(libs.glob("libstd-*.rlib")), f"Missing Rust target {target}")
    android = ROOT / "android"
    wrapper = (android / "gradle/wrapper/gradle-wrapper.properties").read_text()
    plugins = (android / "build.gradle.kts").read_text()
    require(f'gradle-{t["gradle"]}-bin.zip' in wrapper, "Update the Gradle pin")
    for key in ("androidPlugin", "kotlin"):
        require(f'version "{t[key]}"' in plugins, f"Update the {key} pin")
    env = os.environ.copy()
    for k in ("CARGO_TARGET_DIR", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "ANDROID_NDK_HOME",
              "ANDROID_SDK_ROOT", "RUST_PROFILE", "MIN_API"):
        env.pop(k, None)
    env.update(TZ="UTC", LC_ALL="C.UTF-8", CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0",
               ANDROID_HOME=str(sdk), JAVA_HOME=str(java))
    return env


def apk_entries(apk):
    with zipfile.ZipFile(apk) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), f"Duplicate entry in {apk}")
        return {name: sha(z.read(name)) for name in sorted(names)}


def collect(source, dest, variant, commit):
    build = source / "android/signer/build"
    release = build / "outputs/apk/release"
    meta = json.loads((release / "output-metadata.json").read_text())
    require(meta["applicationId"] == PACKAGES[variant] and meta["variantName"] == "release",
            "Wrong package or build type")
    element, = meta["elements"]
    apk = release / "signer-release-unsigned.apk"
    require(element["outputFile"] == apk.name, "Unexpected APK output")
    entries = apk_entries(apk)
    native = {k: v for k, v in entries.items() if k.startswith("lib/")}
    require({k.split("/")[1] for k in native if k.endswith("/libwinterlock_admin.so")} == ABIS,
            "Missing or unexpected native ABI")
    bindings = build / "rust/kotlin"
    kotlin = {str(f.relative_to(bindings)): sha(f.read_bytes()) for f in sorted(bindings.rglob("*.kt"))}
    require(kotlin, "No UniFFI bindings generated")
    record = dict(commit=commit, variant=variant, package=meta["applicationId"],
                  version=element["versionName"], versionCode=element["versionCode"],
                  tools=TOOLS, sha256=sha(apk.read_bytes()), bytes=apk.stat().st_size,
                  native=native, bindings=kotlin)
    dest.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(apk, dest / "unsigned.apk")
    (dest / "build.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    print(f'{variant} {commit} {record["sha256"]} {dest}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=[*PACKAGES, "both"])
    parser.add_argument("output", type=Path, help="New directory for each variant under this path")
    parser.add_argument("--offline", action="store_true", help="Use cached Gradle and Cargo dependencies")
    args = parser.parse_args()
    require(not read("git", "status", "--porcelain", "--untracked-files=normal"),
            "Commit or set aside changes first. Builds use tracked files at HEAD.")
    commit = read("git", "rev-parse", "HEAD")
    env = environment()
    variants = list(PACKAGES) if args.variant == "both" else [args.variant]
    for variant in variants:
        require(not (args.output / variant).exists(), f"Output exists: {args.output / variant}")
    with tempfile.TemporaryDirectory(prefix="winterlock-build-") as tmp:
        source = Path(tmp)
        with subprocess.Popen(["git", "archive", commit], cwd=ROOT, stdout=subprocess.PIPE) as archive:
            subprocess.run(["tar", "-xf", "-", "-C", source], stdin=archive.stdout, check=True)
            require(archive.wait() == 0, "git archive failed")
        cmd = ["./gradlew", "--max-workers=4", "--no-build-cache", "--dependency-verification", "strict"]
        if args.offline:
            env["CARGO_NET_OFFLINE"] = "true"
            cmd.append("--offline")
        for variant in variants:
            flag = "true" if variant == "testnet" else "false"
            subprocess.run([*cmd, "-PcompanionPhone=" + flag, ":signer:assembleRelease"],
                           cwd=source / "android", env=env, check=True)
            collect(source, args.output / variant, variant, commit)


if __name__ == "__main__":
    main()
