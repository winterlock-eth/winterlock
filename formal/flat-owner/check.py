#!/usr/bin/env python3
"""Check all named results in this Lean experiment from a clean source copy."""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def named_results():
    # The experiment uses one namespace per file. Fail if that layout changes.
    for path in sorted((ROOT / "Flat").rglob("*.lean")):
        source = path.read_text()
        namespaces = re.findall(r"^namespace (\S+)", source, re.M)
        if len(namespaces) != 1:
            raise SystemExit(f"Review namespace handling for {path}")
        for name in re.findall(r"^(?:theorem|lemma) (\S+)", source, re.M):
            yield namespaces[0] + "." + name


def check():
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    expected = list(named_results())
    printed = [line.split()[-1] for line in (ROOT / "test/axioms.lean").read_text().splitlines()
               if line.startswith("#print axioms ")]
    if sorted(expected) != sorted(printed) or len(set(printed)) != len(printed):
        raise SystemExit(f"Review test/axioms.lean for duplicates and {set(expected) ^ set(printed)}")
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "flat-owner"
        target.mkdir()
        for name in ("Flat", "Flat.lean", "lakefile.lean", "lake-manifest.json", "lean-toolchain", "test"):
            source = ROOT / name
            (shutil.copytree if source.is_dir() else shutil.copy2)(source, target / name)
        for library, files in (("device/Device", ("OneTime.lean", "Spec.lean")),
                               ("owner/Owner", ("Model.lean", "Props.lean"))):
            specs = target.parent / library
            specs.mkdir(parents=True)
            for name in files:
                shutil.copy2(ROOT.parent / library / name, specs / name)
        subprocess.run([lake, "build"], cwd=target, check=True)
        vectors = subprocess.check_output(
            [lake, "env", "lean", "--run", "test/permissions.lean"], cwd=target, text=True
        ).strip()
        fixture = ROOT.parents[1] / "contracts/test/flat/PermissionVectors.sol"
        if re.findall(r'hex"([0-9a-f]+)"', fixture.read_text()) != [vectors] or len(vectors) != 94:
            raise SystemExit("Refresh PermissionVectors.sol from test/permissions.lean")
        report = subprocess.check_output([lake, "env", "lean", "test/axioms.lean"], cwd=target, text=True)
    names = []
    used = set()
    for line in report.splitlines():
        item = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if not item:
            raise SystemExit(f"Unexpected Lean output: {line}")
        names.append(item[1])
        if item[2]:
            used.update(item[2].split(", "))
    if names != printed or not used <= STANDARD:
        raise SystemExit(f"Review order, missing results or nonstandard axioms: {used - STANDARD}")
    print(f"Checked {len(names)} named results. Axioms: {', '.join(sorted(used))}.")


if __name__ == "__main__":
    check()
