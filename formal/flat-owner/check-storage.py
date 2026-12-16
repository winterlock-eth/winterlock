#!/usr/bin/env python3
"""Check the Lean storage interpretation against fresh, isolated Forge artifacts."""

from copy import deepcopy
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from forge_inputs import CONTRACTS, stage_deployment

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "storage" / "Layout.lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Slot numbers, offsets and byte widths come from Lean. Also require the
# compiler's nominal types, since changing a mapping key preserves its width.
TYPES = {
    "_era": "uint64", "_created": "uint64", "_rootWritten": "bool", "_planHash": "bytes32",
    "groups": "mapping(uint64 => mapping(uint64 => struct FlatOwner.Head))",
    "rows": "mapping(uint128 => struct FlatOwner.Stored)",
    "profiles": "mapping(bytes32 => struct Profile)",
    "status": "mapping(bytes32 => struct FlatOwner.Status)",
    "dated": "mapping(uint128 => bytes32)",
    "Head.digest": "bytes32", "Head.epoch": "uint64", "Head.writes": "uint64",
    "Stored.material": "bytes32", "Stored.stamp": "bytes32", "Stored.scope": "address",
    "Stored.start": "uint64", "Stored.height": "uint8", "Stored.rights": "uint8", "Stored.builtin": "uint8",
    "Stored.era": "uint64", "Stored.epoch": "uint64", "Stored.profile": "bytes32",
    "Status.admitted": "uint64", "Status.retired": "bool",
    "Profile.adapter": "address", "Profile.runtime": "bytes32", "Profile.dependency": "address",
    "Profile.dependencyRuntime": "bytes32", "Profile.parameters": "bytes32", "Profile.oneTime": "bool",
}
# Built-in profile codes as Profiles.builtin numbers them, by manifest name.
BUILTINS = {1: "leanSphincsF", 2: "leanSphincsOriginal", 3: "d6"}


def proof(work):
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    subprocess.run([lake, "build", "Flat.Agile.Safety"], cwd=ROOT, check=True)
    source = LEAN.read_text()
    names = re.findall(r"^theorem (\w+)", source, re.M)
    expected_names = {
        "rowId_split", "eraOf_pos", "eraOf_stored", "first_word", "counters", "key_fields", "status_fields",
        "builtinCode_lt", "builtin_roundtrip", "genesis_builtin", "planOf_stored", "headAt_epoch",
        "ban", "inactive_after_reset", "profileId_stored", "live_stored", "genesis_live", "tag_kept", "stale",
        "retire_invalidates", "reset_invalidates", "invalidation_witness", "tree_permission", "recovery_permission",
        "live_registration", "manager_from_storage", "configure_catalog", "reset_catalog",
        "initial_row", "bootstrap_word", "bootstrap_live", "bootstrap_rep", "bootstrap",
    }
    if set(names) != expected_names or len(names) != len(expected_names):
        raise SystemExit(f"Review Lean storage results: {set(names) ^ expected_names}")
    prints = "".join(f"#print axioms Flat.Storage.{name}\n" for name in names)
    audit = work / "Audit.lean"
    audit.write_text(source + "\n" + prints + """
#eval do
  for (name, f) in Flat.Storage.layout do
    IO.println s!"{name} {f.slot} {f.offset} {f.size}"
  for (code, id, p) in Flat.Storage.builtins do
    IO.println s!"builtin {code} {id} {p.adapter} {p.runtime} {p.dependency} {p.dependencyRuntime} {p.parameters} {p.oneTime}"
  IO.println s!"genesis {Flat.Storage.genesisId}"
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
    expected, builtins, genesis = {}, {}, None
    for line in lines:
        item = line.split()
        if item[0] == "builtin":
            code, *words, one_time = item[1:]
            builtins[int(code)] = ([int(w) for w in words], one_time == "true")
        elif item[0] == "genesis":
            genesis = int(item[1])
        else:
            name, slot, offset, width = item
            if name in expected:
                raise SystemExit(f"Duplicate Lean storage field {name}")
            expected[name] = (int(slot), int(offset), int(width), TYPES[name])
    if expected.keys() != TYPES.keys() or len(lines) != len(expected) + len(builtins) + 1:
        raise SystemExit("Unexpected Lean storage fields")
    print(f"Checked {len(names)} Lean storage results.")
    return expected, builtins, genesis


def compare_builtins(manifest, builtins, genesis):
    """The Lean constants are the manifest's built-in profiles, in code order."""
    if sorted(builtins) != sorted(BUILTINS):
        raise ValueError("Unexpected built-in codes in Lean")
    for code, name in BUILTINS.items():
        entry = manifest["profiles"][name]
        words, one_time = builtins[code]
        pinned = [int(entry[k], 16) for k in
                  ("id", "adapter", "runtime", "dependency", "dependencyRuntime", "parameters")]
        if words != pinned or one_time != entry["oneTime"]:
            raise ValueError(f"Lean built-in profile {code} differs from the manifest's {name}")
    if genesis != int(manifest["profiles"]["leanSphincsF"]["id"], 16):
        raise ValueError("Lean genesis profile is not leanSphincsF")


def compile_layouts(work):
    # Avoid unrelated Safe dependencies in the proof checkout.
    forge = shutil.which("forge") or Path.home() / ".foundry/bin/forge"
    stage_deployment(work, ROOT / "storage/Bootstrap.s.sol")
    subprocess.run([forge, "build", "--offline", "--extra-output", "storageLayout", "--quiet"],
                   cwd=work, check=True)
    layouts = {name: json.loads((work / "out" / f"{name}.sol" / f"{name}.json").read_text())["storageLayout"]
               for name in ("FlatSafeOwner", "FlatMember")}
    subprocess.run([forge, "script", "script/Bootstrap.s.sol:Bootstrap", "--offline", "--quiet"],
                   cwd=work, check=True)
    print("Checked the one-word constructor storage and the computed genesis on two local members "
          "and the implementation.")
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


MUTATIONS = [("_era", "slot"), ("_rootWritten", "offset"), ("rights", "offset"), ("builtin", "offset"),
             ("retired", "offset"), ("rows", "type"), ("epoch", "size")]


def negative_tests(expected, layout):
    for key, prop in MUTATIONS:
        bad = deepcopy(layout)
        entries = bad["storage"] + [f for info in bad["types"].values() for f in info.get("members", [])]
        field = next(f for f in entries if f["label"] == key)
        if prop == "size":
            bad["types"][field["type"]]["numberOfBytes"] = "16"
        elif prop == "type":
            bad["types"][field["type"]]["label"] = "mapping(uint256 => struct FlatOwner.Stored)"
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
        expected, builtins, genesis = proof(work)
        manifest = json.loads((CONTRACTS / "flat-owner.json").read_text())
        compare_builtins(manifest, builtins, genesis)
        for code, name in BUILTINS.items():
            bad = deepcopy(builtins)
            bad[code][0][code % 6] += 1
            try:
                compare_builtins(manifest, bad, genesis)
            except ValueError:
                continue
            raise SystemExit(f"Missed change to built-in profile {name}")
        print(f"The {len(builtins)} Lean built-in profiles match the manifest and reject three mutations.")
        layouts = compile_layouts(work)
        for name, layout in layouts.items():
            compare(name, expected, fields(layout))
            negative_tests(expected, layout)
            print(f"{name} matches all {len(expected)} fields and rejects {len(MUTATIONS)} layout mutations.")


if __name__ == "__main__":
    check()
