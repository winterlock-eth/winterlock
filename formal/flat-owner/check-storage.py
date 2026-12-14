#!/usr/bin/env python3
"""Check the Lean storage interpretation against fresh, isolated Forge artifacts."""

from copy import deepcopy
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CONTRACTS = ROOT.parents[1] / "contracts"
LEAN = ROOT / "storage" / "Layout.lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Slot numbers, offsets and byte widths come from Lean. Also require the
# compiler's nominal types, since changing a mapping key preserves its width.
TYPES = {
    "era": "uint64", "planHash": "bytes32",
    "groups": "mapping(uint64 => mapping(uint64 => struct FlatOwner.Head))",
    "rows": "mapping(uint128 => struct FlatOwner.Row)",
    "profiles": "mapping(bytes32 => struct Profile)",
    "admitted": "mapping(bytes32 => uint64)", "retired": "mapping(bytes32 => bool)",
    "Head.digest": "bytes32", "Head.epoch": "uint64", "Head.writes": "uint64",
    "Row.key": "struct FlatOwner.Key", "Row.stamp": "bytes32", "Row.era": "uint64", "Row.epoch": "uint64",
    "Key.profile": "bytes32", "Key.material": "bytes32", "Key.scope": "address",
    "Key.start": "uint64", "Key.height": "uint8", "Key.rights": "uint8",
    "Profile.adapter": "address", "Profile.runtime": "bytes32", "Profile.dependency": "address",
    "Profile.dependencyRuntime": "bytes32", "Profile.parameters": "bytes32", "Profile.oneTime": "bool",
}


def proof(work):
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    subprocess.run([lake, "build", "Flat.Agile.Safety"], cwd=ROOT, check=True)
    source = LEAN.read_text()
    names = re.findall(r"^theorem (\w+)", source, re.M)
    expected_names = {
        "rowId_split", "counters", "key_fields", "ban", "inactive_after_reset", "stale",
        "retire_invalidates", "reset_invalidates", "invalidation_witness", "tree_permission", "recovery_permission",
        "live_registration", "manager_from_storage", "configure_catalog", "reset_catalog",
        "initial_row", "bootstrap_key", "bootstrap_live", "bootstrap_rep", "bootstrap",
    }
    if set(names) != expected_names or len(names) != len(expected_names):
        raise SystemExit(f"Review Lean storage results: {set(names) ^ expected_names}")
    prints = "".join(f"#print axioms Flat.Storage.{name}\n" for name in names)
    audit = work / "Audit.lean"
    audit.write_text(source + "\n" + prints + """
#eval do
  for (name, f) in Flat.Storage.layout do
    IO.println s!"{name} {f.slot} {f.offset} {f.size}"
""")
    run = subprocess.run([lake, "env", "lean", "-j2", audit], cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if run.returncode:
        raise SystemExit(run.stdout)
    lines = run.stdout.splitlines()
    for name in names:
        line = lines.pop(0) if lines else ""
        item = re.fullmatch(r"'Flat\.Storage\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if not item or item[1] != name or (item[2] and not set(item[2].split(", ")) <= AXIOMS):
            raise SystemExit(f"Unexpected axiom report for {name}: {line}")
    expected = {}
    for line in lines:
        name, slot, offset, width = line.split()
        expected[name] = (int(slot), int(offset), int(width), TYPES[name])
    if expected.keys() != TYPES.keys() or len(lines) != len(expected):
        raise SystemExit("Unexpected Lean storage fields")
    print(f"Checked {len(names)} Lean storage results.")
    return expected


def compile_layouts(work):
    # Avoid unrelated Safe dependencies in the proof checkout.
    forge = shutil.which("forge") or Path.home() / ".foundry/bin/forge"
    for name in ("foundry.toml", "flat-owner.json"):
        shutil.copyfile(CONTRACTS / name, work / name)
    (work / "script").mkdir()
    for name in ("Create2Deployment.sol", "DeployAdminOwner.s.sol", "DeployFlatOwner.s.sol"):
        shutil.copyfile(CONTRACTS / "script" / name, work / "script" / name)
    shutil.copyfile(ROOT / "storage/Bootstrap.s.sol", work / "script/Bootstrap.s.sol")
    shutil.copytree(CONTRACTS / "src", work / "src", ignore=shutil.ignore_patterns("FlatTransactionGuard.sol"))
    subprocess.run([forge, "build", "--offline", "--extra-output", "storageLayout", "--quiet"],
                   cwd=work, check=True)
    layouts = {name: json.loads((work / "out" / f"{name}.sol" / f"{name}.json").read_text())["storageLayout"]
               for name in ("FlatSafeOwner", "FlatMember")}
    subprocess.run([forge, "script", "script/Bootstrap.s.sol:Bootstrap", "--offline", "--quiet"],
                   cwd=work, check=True)
    print("Checked raw constructor storage on two local members.")
    return layouts


def fields(layout):
    types = layout["types"]
    result = {}

    def add(prefix, entries):
        for item in entries:
            name = prefix + item["label"]
            if name in result:
                raise ValueError(f"Duplicate storage field {name}")
            info = types[item["type"]]
            result[name] = (int(item["slot"]), item["offset"], int(info["numberOfBytes"]), info["label"])

    add("", layout["storage"])
    for info in types.values():
        if "members" in info:
            name = info["label"].removeprefix("struct ").removeprefix("FlatOwner.")
            add(name + ".", info["members"])
    return result


def compare(name, expected, actual):
    mismatches = [k for k in sorted(expected.keys() | actual.keys()) if expected.get(k) != actual.get(k)]
    if mismatches:
        raise ValueError(f"Storage layout mismatch for {name} at {', '.join(mismatches)}")


def negative_tests(expected, layout):
    for key, prop in [("era", "slot"), ("rights", "offset"), ("rows", "type"), ("epoch", "size")]:
        bad = deepcopy(layout)
        entries = bad["storage"] + [f for info in bad["types"].values() for f in info.get("members", [])]
        field = next(f for f in entries if f["label"] == key)
        if prop == "size":
            bad["types"][field["type"]]["numberOfBytes"] = "16"
        elif prop == "type":
            bad["types"][field["type"]]["label"] = "mapping(uint256 => struct FlatOwner.Row)"
        else:
            field[prop] = int(field[prop]) + 1
        try:
            compare("mutated fixture", expected, fields(bad))
        except ValueError:
            continue
        raise SystemExit(f"Missed change to {key} {prop}")


def check():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        expected = proof(work)
        layouts = compile_layouts(work)
        for name, layout in layouts.items():
            compare(name, expected, fields(layout))
            negative_tests(expected, layout)
            print(f"{name} matches all {len(expected)} fields and rejects four layout mutations.")


if __name__ == "__main__":
    check()
