#!/usr/bin/env python3
"""Apply the repository's Blanc patch to a Blanc package that Lake fetched.

Lake fetches Blanc at the revision that formal/*/lake-manifest.json pins. blanc-extcodecopy.patch (see README.md in
this folder) adds EXTCODECOPY to Blanc's lifter and checker. This script brings each Blanc checkout to that revision
with the patch applied:

  - a checkout of the pinned revision whose files are as fetched gets the patched files;
  - a checkout that already has the patch is left as it is, so a second run changes nothing;
  - anything else stops with an error and changes nothing: no checkout, another revision, local changes to other
    files, or a patched file whose text is neither the fetched nor the patched one.

The script works out the expected text of each file from the revision's own git objects and the patch, and compares
the files byte for byte. It never trusts a partly applied state.

Usage:  python3 formal/patches/blanc.py [--check] [PATH...]

PATH is a formal/* project that pins Blanc (then its packages folder's blanc) or a Blanc checkout. With no PATH, every
formal/* project that pins Blanc. --check changes nothing and fails unless each Blanc has the patch. Run it after Lake
fetches the packages (`lake exe cache get`, `lake update`) and before `lake build`. check-proofs.py and the flat owner
checks run it themselves before each build.
"""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent
PATCH = HERE / "blanc-extcodecopy.patch"
# The Blanc revision the patch is made for: the one formal/*/lake-manifest.json pins (skbaek/blanc).
REVISION = "251128de090c5b14c655d9be5dfbc7dd35076a92"


class PatchError(Exception):
    pass


def git(directory, *args):
    p = subprocess.run(["git", "-C", str(directory), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise PatchError(f"git {' '.join(args)} in {directory} failed: {p.stderr.decode().strip()}")
    return p.stdout


def patched_files():
    """The files the patch changes. It only changes existing files: no new, removed or renamed ones."""
    text = PATCH.read_text()
    pairs = re.findall(r"^diff --git a/(\S+) b/(\S+)$", text, re.M)
    if not pairs or any(a != b for a, b in pairs) or re.search(r"^(new|deleted) file mode|^rename ", text, re.M):
        raise PatchError(f"{PATCH} must change existing files only")
    return [a for a, _ in pairs]


def expected(blanc):
    """For each file the patch changes: its bytes at REVISION and its bytes with the patch applied."""
    original = {f: git(blanc, "cat-file", "blob", f"{REVISION}:{f}") for f in patched_files()}
    with tempfile.TemporaryDirectory() as tmp:
        git(tmp, "init", "-q")
        for f, data in original.items():
            path = Path(tmp, f)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        p = subprocess.run(["git", "-C", tmp, "apply", str(PATCH)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if p.returncode:
            raise PatchError(f"{PATCH.name} does not apply to Blanc {REVISION}: {p.stderr.decode().strip()}")
        patched = {f: Path(tmp, f).read_bytes() for f in original}
    return {f: (original[f], patched[f]) for f in original}


def local_changes(blanc):
    """Tracked files whose contents differ from the checked-out revision. git compares the contents of files whose
    stat data changed (a copied or restored checkout) and, without optional locks, writes nothing to the checkout."""
    out = git(blanc, "--no-optional-locks", "status", "--porcelain=v1", "-z", "--untracked-files=no").decode()
    entries = out.split("\0")
    changed = []
    while entries:
        entry = entries.pop(0)
        if not entry:
            continue
        changed.append(entry[3:])
        if entry[0] in "RC":  # a rename or copy lists its source next
            changed.append(entries.pop(0))
    return changed


def ensure(blanc, check=False):
    """Bring one Blanc checkout to REVISION with the patch, or with check=True only confirm it is there.
    Returns the files written (none when the patch was already there)."""
    blanc = Path(blanc).resolve()
    if not blanc.is_dir():
        raise PatchError(f"No Blanc checkout at {blanc}. Let Lake fetch the packages first (lake exe cache get).")
    top = Path(git(blanc, "rev-parse", "--show-toplevel").decode().strip()).resolve()
    if top != blanc:
        raise PatchError(f"{blanc} is not a git checkout of Blanc (it lies in the repository at {top}).")
    head = git(blanc, "rev-parse", "HEAD").decode().strip()
    if head != REVISION:
        raise PatchError(f"Blanc at {blanc} is at revision {head}, and {PATCH.name} is for {REVISION}. "
                         "Port the patch to the new revision and update formal/patches before building.")
    files = expected(blanc)
    other = sorted(set(local_changes(blanc)) - set(files))
    if other:
        raise PatchError(f"Blanc at {blanc} has local changes beyond the patch: {', '.join(other)}. "
                         f"Restore them (git -C {blanc} checkout -- FILE) and run again.")
    state = {}
    for f, (fetched, patched) in files.items():
        data = (blanc / f).read_bytes()
        state[f] = "patched" if data == patched else "as fetched" if data == fetched else "changed otherwise"
    todo = [f for f, s in state.items() if s != "patched"]
    if not todo:
        return []
    summary = "; ".join(f"{f}: {s}" for f, s in state.items())
    if check:
        raise PatchError(f"Blanc at {blanc} does not have {PATCH.name} ({summary}). "
                         f"Apply it with python3 {Path(__file__).relative_to(FORMAL.parent)} {blanc}.")
    if any(state[f] != "as fetched" for f in todo):
        raise PatchError(f"{PATCH.name} does not apply cleanly to Blanc at {blanc} ({summary}). "
                         f"Restore the files (git -C {blanc} checkout -- FILE) and run again.")
    for f in todo:
        path = blanc / f
        tmp = path.with_name(path.name + ".patching")
        tmp.write_bytes(files[f][1])
        shutil.copymode(path, tmp)
        os.replace(tmp, path)
    wrong = [f for f in files if (blanc / f).read_bytes() != files[f][1]]
    if wrong:
        raise PatchError(f"Writing the patched files of Blanc at {blanc} failed: {', '.join(wrong)}")
    return todo


def blanc_of(project):
    """The Blanc checkout of a Lake project, or None when its manifest pins no Blanc."""
    project = Path(project)
    manifest = json.loads((project / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        if package["name"] == "blanc":
            if package.get("rev") != REVISION:
                raise PatchError(f"{project} pins Blanc at {package.get('rev')}, and {PATCH.name} is for {REVISION}. "
                                 "Port the patch to the new revision and update formal/patches.")
            return project / manifest.get("packagesDir", ".lake/packages") / "blanc"
    return None


def projects():
    """Every formal/* Lake project whose manifest pins Blanc."""
    return [p for p in sorted(FORMAL.iterdir()) if (p / "lake-manifest.json").exists() and blanc_of(p)]


def lake():
    return shutil.which("lake") or str(Path.home() / ".elan/bin/lake")


def prepare(*paths, check=False, built=False, log=print):
    """ensure() for each project's Blanc (a packages folder that projects share counts once) or each Blanc checkout.
    built=True also requires each project's build to be up to date with its patched Blanc (lake build --no-build), so
    that no .olean compiled against the fetched Blanc is combined with the patched one."""
    seen = set()
    for path in map(Path, paths or projects()):
        blanc = blanc_of(path) if (path / "lake-manifest.json").exists() else None
        if blanc is None:
            if not (path / "Blanc" / "Lift" / "Transfer.lean").exists():
                raise PatchError(f"{path} is neither a Lake project that pins Blanc nor a Blanc checkout.")
            blanc = path
        key = blanc.resolve()
        if key not in seen:
            seen.add(key)
            written = ensure(blanc, check)
            log(f"Blanc patch: {'applied to ' + ', '.join(written) if written else 'present'} in {key}")
        if built and blanc != path:
            p = subprocess.run([lake(), "build", "--no-build"], cwd=path, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
            if p.returncode:
                tail = "\n".join(p.stdout.splitlines()[-5:])
                raise PatchError(f"The build of {path} is not up to date with its sources and the patched Blanc "
                                 f"({key}). Build it first (./check-proofs.py proofs, or lake build in {path}).\n{tail}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="change nothing; fail unless each Blanc is patched")
    parser.add_argument("paths", nargs="*", metavar="PATH", help="a formal/* project or a Blanc checkout")
    args = parser.parse_args()
    try:
        prepare(*args.paths, check=args.check)
    except PatchError as e:
        sys.exit(f"FAIL  {e}")


if __name__ == "__main__":
    main()
