#!/usr/bin/env python3
"""Check FlatMember forwarding against a fresh Forge deployment and the candidate pins.

Run after the repository's check-proofs.py proofs and bytes jobs. This separate
check uses the built owner-evm dependencies and the flat model together.
"""

import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from forge_inputs import CONTRACTS, stage_deployment
from implementation.verify import prepare_blanc

HERE = Path(__file__).resolve().parent
OWNER = HERE.parent / "owner-evm"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = ["proxy_len", "runtime_len", "runtime_bytes", "decode_prefix", "jump_prefix",
            "before", "afterCall", "child_context", "spawn", "forward", "lifts_step"]
# Forward.lean evaluates its member image at this key to fix the byte order.
TEST_KEY = bytes(range(32))


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def proof():
    prepare_blanc()  # Forward.lean builds on owner-evm's Blanc: the patched one (formal/patches)
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    subprocess.run([lake, "build", "Flat.Agile.Safety"], cwd=HERE, check=True)
    env = dict(os.environ, LEAN_PATH=str(HERE / ".lake/build/lib/lean"))
    source = HERE / "proxy/Forward.lean"
    out = subprocess.run([lake, "env", "lean", "-j1", str(source)], cwd=OWNER,
                         env=env, text=True, stdout=subprocess.PIPE)
    require(out.returncode == 0, out.stdout)
    lines = check_axioms(out.stdout, "FlatProxy", THEOREMS)
    require(len(lines) == 3, f"Unexpected Lean output: {lines[3:]}")
    image = bytes(json.loads(lines[1]))
    require(bytes(json.loads(lines[2])) == image + TEST_KEY,
            "Lean's member runtime is not the proxy followed by the big-endian key")
    return int(lines[0]), image


def keccak(data):
    cast = shutil.which("cast") or Path.home() / ".foundry/bin/cast"
    return subprocess.check_output([cast, "keccak", "0x" + data.hex()], text=True).strip()


def check_axioms(output, namespace, theorems):
    lines = output.splitlines()
    for name in theorems:
        expected = f"'{namespace}.{name}'"
        line = lines.pop(0) if lines else ""
        item = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        require(item and line.startswith(expected), f"Missing proof {expected}. Lean returned {line}")
        require(not item[2] or set(item[2].split(", ")) <= AXIOMS, "Unexpected axioms in " + line)
    return lines


def deployment():
    forge = shutil.which("forge") or Path.home() / ".foundry/bin/forge"
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        stage_deployment(work, CONTRACTS / "script/CheckFlatProxy.s.sol")
        result = json.loads(subprocess.check_output(
            [forge, "script", "script/CheckFlatProxy.s.sol:CheckFlatProxy", "--json", "--offline"],
            cwd=work))
        artifact = json.loads((work / "out/FlatSafeOwner.sol/FlatSafeOwner.json").read_text())
        member = json.loads((work / "out/FlatMember.sol/FlatMember.json").read_text())
        adapter = json.loads((work / "out/Profiles.sol/LeanSphincsProfile.json").read_text())
        tree = json.loads((work / "out/Profiles.sol/D6Profile.json").read_text())
    require(result["success"], "Local FlatMember deployment failed")
    actual = {name: entry["value"] for name, entry in result["returns"].items()}
    require(actual["implementationRuntime"] == artifact["deployedBytecode"]["object"],
            "Deployed implementation differs from the build artifact")
    require(actual["adapterRuntime"] == adapter["deployedBytecode"]["object"],
            "Deployed adapter differs from the build artifact")
    reference = (HERE.parent / "lsf/LeanSphincsFVerifier.runtime.hex").read_text()
    require(bytes.fromhex(actual["verifierRuntime"][2:]) == bytes.fromhex(reference),
            "Deployed leanSphincs-f verifier differs from the proved runtime")
    require(actual["d6Runtime"] == tree["deployedBytecode"]["object"],
            "Deployed D6 adapter differs from the build artifact")
    wots = (HERE.parent / "wots/test/WotsVerifierD6.runtime.hex").read_text()
    require(bytes.fromhex(actual["wotsRuntime"][2:]) == bytes.fromhex(wots),
            "Deployed WOTS verifier differs from the proved runtime")
    actual["memberCreation"] = member["bytecode"]["object"]
    actual["methods"] = artifact["methodIdentifiers"]
    return actual


def compare(manifest, size, image, actual, hashes):
    target = manifest["contracts"]["FlatSafeOwner"]
    member = manifest["member"]
    require(manifest["status"] == "local-only" and manifest["chains"] and
            all(c["deploy"] is False and c["verified"] is False for c in manifest["chains"].values()),
            "The flat owner candidate must keep deployment and verification approvals disabled")
    material = bytes.fromhex(member["example"]["material"][2:])
    runtime = bytes.fromhex(actual["runtime"][2:])
    require(len(image) == 45 and len(material) == 32 and runtime == image + material,
            "FlatMember deployed bytes differ from the proved proxy followed by the example key")
    require(bytes.fromhex(member["runtimePrefix"][2:]) == image and
            member["runtimePrefixKeccak256"] == hashes["prefix"],
            "The manifest's member prefix differs from the proved proxy")
    require("0x" + image[10:30].hex() == actual["implementation"].lower() == target["address"].lower(),
            "FlatMember implementation target differs from the deployment pin")
    require(int(actual["implementationSize"]) == size and
            actual["implementationHash"] == target["runtimeKeccak256"],
            "FlatSafeOwner length or runtime hash differs")
    require(actual["memberHash"] == member["example"]["runtimeKeccak256"] == hashes["member"] and
            actual["example"].lower() == member["example"]["address"].lower(),
            "FlatMember runtime hash or example address differs")
    # The member constructor pins the implementation by hash and no longer embeds its runtime.
    creation = bytes.fromhex(actual["memberCreation"][2:])
    implementation = bytes.fromhex(actual["implementationRuntime"][2:])
    pin = bytes.fromhex(target["runtimeKeccak256"][2:])
    require(creation.count(b"\x7f" + pin) == 1 and implementation not in creation,
            "FlatMember creation code must compare against FLAT_SAFE_OWNER_RUNTIME, not embed the runtime")
    word = bytes(12) + bytes.fromhex(target["address"][2:])
    require(bytes.fromhex(member["initCodePrefix"][2:]) == creation + word,
            "The manifest's member init code prefix differs from the build")


def check(implementation=False, work=None, only=None, jobs=2, write_statements=False):
    manifest = json.loads((CONTRACTS / "flat-owner.json").read_text())
    size, image = proof()
    actual = deployment()
    material = bytes.fromhex(manifest["member"]["example"]["material"][2:])
    hashes = {"prefix": keccak(image), "member": keccak(image + material)}
    compare(manifest, size, image, actual, hashes)

    chain = next(iter(manifest["chains"]))
    mutations = [
        (("contracts", "FlatSafeOwner", "address"), "0x" + "00" * 20),
        (("contracts", "FlatSafeOwner", "runtimeKeccak256"), "0x" + "00" * 32),
        (("member", "runtimePrefix"), "0x" + image[:-1].hex() + "00"),
        (("member", "runtimePrefixKeccak256"), "0x" + "00" * 32),
        (("member", "example", "runtimeKeccak256"), "0x" + "00" * 32),
        (("member", "example", "material"), "0x" + "00" * 31 + "01"),
        (("member", "example", "address"), "0x" + "00" * 20),
        (("member", "initCodePrefix"), manifest["member"]["initCodePrefix"][:-2] + "00"),
        (("chains", chain, "deploy"), True),
        (("chains", chain, "verified"), True),
    ]
    for path, replacement in mutations:
        bad = deepcopy(manifest)
        obj = bad
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = replacement
        try:
            compare(bad, size, image, actual, hashes)
        except SystemExit:
            continue
        raise SystemExit("Accepted an invalid candidate pin at " + ".".join(path))
    print(f"Rejected {len(mutations)} candidate manifest mutations.")
    print(f"Checked {len(THEOREMS)} FlatProxy results. All 45 proxy bytes match and the example member "
          f"is the proxy followed by its 32-byte key. Target {actual['implementation']} ({size} bytes). "
          "Child behavior is conditional.")

    if implementation:
        from implementation.verify import verify
        verify(bytes.fromhex(actual["implementationRuntime"][2:]), bytes.fromhex(actual["adapterRuntime"][2:]),
               actual["methods"], check_axioms, bytes.fromhex(actual["memberCreation"][2:]),
               bytes.fromhex(manifest["member"]["initCodePrefix"][2:]),
               bytes.fromhex(manifest["member"]["example"]["material"][2:]),
               bytes.fromhex(actual["d6Runtime"][2:]), work=work, only=only, jobs=jobs,
               write_statements=write_statements)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--implementation", action="store_true",
                        help="also generate and kernel-check the FlatSafeOwner implementation lift")
    # The transaction guard is not covered for this runtime: check-guard.py and the guard
    # modules are kept, but no option runs them.
    parser.add_argument("--work", metavar="DIR",
                        help="developer mode: keep the implementation proof in DIR and compile only changed modules")
    parser.add_argument("--only", nargs="*", metavar="FOLDER",
                        help="developer mode: check the base and these proof folders of implementation/ (e.g. retire edit);"
                             " with no folder, the base alone")
    parser.add_argument("--jobs", type=int, default=2, help="certificate parts compiled side by side (default 2)")
    parser.add_argument("--write-statements", action="store_true",
                        help="record the printed statements in implementation/statements.json instead of comparing"
                             " them (review every change first); implies --implementation")
    args = parser.parse_args()
    if args.only is not None and args.work is None:
        parser.error("--only needs --work")
    check(args.implementation or args.work is not None or args.write_statements, args.work, args.only, args.jobs,
          args.write_statements)
