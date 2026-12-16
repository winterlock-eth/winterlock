#!/usr/bin/env python3
"""Check both local guard fixtures. Add --lift after building owner-evm to prove both previews and transaction hooks."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

from forge_inputs import CONTRACTS, stage_deployment
from implementation import verify

HERE = Path(__file__).resolve().parent
SAFE = Path("lib/safe-smart-account-v1.5.0")
# The Safe execution assumptions in implementation/guard/BUNDLE.md refer to exactly these sources.
SAFE_RELEASES = {
    Path("lib/safe-smart-account-v1.4.1"): "bf943f80fec5ac647159d26161446ac5d716a294",
    SAFE: "dc437e8fba8b4805d76bcbd1c668c9fd3d1e83be",
}
SAFE_INPUTS = ("base/GuardManager.sol", "common/SelfAuthorized.sol", "interfaces/IERC165.sol",
               "interfaces/IGuardManager.sol", "libraries/Enum.sol", "libraries/ErrorMessage.sol")
NAMESPACE = "Blanc.Lift.FlatTransactionGuard"
METHOD = "preview(bytes32,bytes32,bytes)"
HOOK = "checkTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes,address)"
TEMPLATE = "19b83de98046dc73e0c2819a02c72b7d8f0554733eb377f5e803a17af950255d"
IMAGES = {
    "history": "9e8bb08d44c34c1f4d4869e40f667336a56037c73ae64eaf68b0a80cbc0a5808",
    "current": "c760f4300d0b2b1eaa58e616aef8d8f0853f3070d694051f4022756984872e02",
}
SLOTS = {
    "safe": [298, 745, 917, 1045, 1537, 1691],
    "ownerRuntime": [451, 2607],
    "maxLinks": [245, 1202, 1280, 3100],
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def stage(work, safe):
    stage_deployment(work, HERE / "guard/CheckGuard.s.sol")
    guard = Path("src/flat/FlatTransactionGuard.sol")
    shutil.copyfile(CONTRACTS / guard, work / guard)
    # Use the superproject's gitlink even when the working tree is dirty.
    for path, expected in SAFE_RELEASES.items():
        revision = subprocess.check_output(
            ["git", "rev-parse", f"HEAD:contracts/{path}"], cwd=CONTRACTS, text=True).strip()
        require(revision == expected, f"Review Safe signature and hook semantics for changed {path}")
    revision = SAFE_RELEASES[SAFE]
    require(safe.is_dir(), f"Run git submodule update --init contracts/{SAFE}")
    for name in SAFE_INPUTS:
        target = work / SAFE / "contracts" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(["git", "cat-file", "blob", f"{revision}:contracts/{name}"],
                                cwd=safe, capture_output=True)
        require(result.returncode == 0,
                f"Missing pinned Safe source {name}. Run git submodule update --init contracts/{SAFE}")
        target.write_bytes(result.stdout)


def template(artifact):
    runtime = artifact["deployedBytecode"]
    code = bytes.fromhex(runtime["object"].removeprefix("0x"))
    require(hashlib.sha256(code).hexdigest() == TEMPLATE, "Guard runtime template changed")
    # Compiler IDs vary with the source set. Resolve names in this compilation's AST.
    fields = {str(node["id"]): node["name"] for contract in artifact["ast"]["nodes"]
              if contract.get("name") == "FlatTransactionGuard" for node in contract["nodes"]
              if node.get("mutability") == "immutable"}
    refs = runtime["immutableReferences"]
    require(set(fields) == set(refs) and sorted(fields.values()) == sorted(SLOTS),
            "Unexpected immutable fields in the guard artifact")
    for identity, entries in refs.items():
        name = fields[identity]
        expected = [{"start": i, "length": 32} for i in SLOTS[name]]
        require(entries == expected, f"Unexpected locations for {name}")
        for i in SLOTS[name]:
            require(code[i-1:i+32] == b"\x7f" + bytes(32), f"Invalid PUSH32 slot for {name}")
    return code


def check_image(code, values, actual):
    expected = bytearray(code)
    for name, slots in SLOTS.items():
        for i in slots:
            expected[i:i+32] = values[name].to_bytes(32, "big")
    require(actual == expected, "Guard deployment differs from the fully instantiated template")


def deployment(work, safe):
    stage(work, safe)
    manifest = json.loads((work / "flat-owner.json").read_text())
    member = manifest["member"]["runtimeKeccak256"]
    direct = manifest["contracts"]["FlatSafeOwner"]["runtimeKeccak256"]
    forge = shutil.which("forge") or Path.home() / ".foundry/bin/forge"
    result = json.loads(subprocess.check_output(
        [forge, "script", "script/CheckGuard.s.sol:CheckGuard", "--json", "--offline", "--ast",
         "--sig", "run(bytes32,bytes32)", member, direct], cwd=work))
    require(result["success"], "Guard preview fixture failed")
    artifact = json.loads((work / "out/FlatTransactionGuard.sol/FlatTransactionGuard.json").read_text())
    code = template(artifact)
    fixtures = {
        "history": dict(safe=int("11" * 20, 16), ownerRuntime=int(member, 16), maxLinks=256),
        "current": dict(safe=int("22" * 20, 16), ownerRuntime=int(direct, 16), maxLinks=0),
    }
    # Flip a non-immutable byte and the low byte of every individual operand.
    mutations = [0, *(offset + 31 for slots in SLOTS.values() for offset in slots)]
    images = {}
    for mode, values in fixtures.items():
        image = bytes.fromhex(result["returns"][mode]["value"].removeprefix("0x"))
        check_image(code, values, image)
        require(hashlib.sha256(image).hexdigest() == IMAGES[mode], f"{mode} guard pin changed")
        for i in mutations:
            bad = bytearray(image)
            bad[i] ^= 1
            try:
                check_image(code, values, bad)
            except SystemExit:
                continue
            raise SystemExit(f"Accepted a mutated {mode} guard at byte {i}")
        images[mode] = image
    print(f"Checked both {len(code)}-byte guard fixtures and rejected "
          f"{len(mutations) * len(images)} runtime mutations.")
    return images, [str(int(artifact["methodIdentifiers"][m], 16)) for m in (METHOD, HOOK)]


def compile_lean(work, env, names):
    lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"
    output = ""
    for name in names:
        args = [lean, "-j1", "-DElab.async=false", "-s32768", "-DmaxRecDepth=4096",
                "-DmaxHeartbeats=3000000", "-o", f"FlatV/{name}.olean", f"FlatV/{name}.lean"]
        result = subprocess.run(args, cwd=work, env=env, text=True, stdout=subprocess.PIPE)
        require(result.returncode == 0, result.stdout or f"Lean failed for {name}")
        output += result.stdout
    return output


def combined(work, mode, owner, env, check_axioms):
    # Both builds are fresh in this process. Add only missing imports
    # after checking the guard independently, keeping its certificate.
    src = work / "FlatV"
    names = ["Combined", f"Combined{mode.title()}"]
    for module in (owner / "FlatV").glob("*.olean"):
        target = src / module.name
        if module.stem not in names and not target.exists():
            target.hardlink_to(module)
    for name in names:
        shutil.copyfile(HERE / "guard" / f"{name}.lean", src / f"{name}.lean")
    output = compile_lean(work, env, names)
    extra = check_axioms(output, NAMESPACE, [f"combined_{mode}"])
    require(not extra, f"Unexpected combined proof output: {extra[:3]}")
    print(f"Checked {mode} hook, owner calls and counted votes together.")


def lift(work, mode, image, selectors, owner=None):
    # Separate modules and certificates for each exact deployment.
    src = work / "FlatV"
    src.mkdir(parents=True)
    verify.generate_adapter(image, work, "Guard", NAMESPACE, IMAGES[mode])
    with (src / "HookConfig.lean").open("w") as config:
        print(f"namespace {NAMESPACE}.Hook", file=config)
        for symbol, field in (("account", "safe"), ("ownerRuntime", "ownerRuntime"), ("limit", "maxLinks")):
            i = SLOTS[field][0]
            print(f"def {symbol} : Nat := 0x{image[i:i+32].hex()}", file=config)
        print(f"end {NAMESPACE}.Hook", file=config)
    shared = ("retire/RetireHash", "retire/BoolReturn", "edit/Registration",
              "guard/GuardBytes", "guard/GuardPreview", "guard/BundleRead",
              "guard/BundleFields", "retire/PresenceInstructions", "guard/BundleRow")
    proofs = ["Entry", "Hash", "Gate"]
    if mode == "history":
        proofs.extend(["Bounds", "Link", "Cutoff", "Permit", "Date", "Loop"])
    hook = ["Slice", "Header", "Part", "Walk", "Copy", "Decode", "Entry", "Getter", "Pin",
            "Fields", "Split", "Transaction", "Check", "Parsed", "Alloc", "Row", "Reply", "Root", "Approve", "Complete"]
    names = ["GuardCert", "GuardCheck", "HookConfig"]
    sources = [HERE / "implementation" / f"{name}.lean" for name in shared]
    sources.extend(HERE / "guard" / f"Preview{name}.lean" for name in proofs)
    sources.append(verify.BLANC / "Blanc/Lift/FrameSkip.lean")
    sources.extend(HERE / "guard" / f"Hook{name}.lean" for name in hook)
    sources.append(HERE / "guard" / f"Preview{mode.title()}.lean")
    for source in sources:
        shutil.copyfile(source, src / source.name)
        names.append(source.stem)
    results = ["cert_check", "lifted", "preview_entry", f"preview_{mode}",
               "Hook.checkTransaction", "Hook.parsed", f"hook_{mode}"]
    with (src / "Report.lean").open("w") as report:
        print(f"import FlatV.Preview{mode.title()}", file=report)
        for result in results:
            print(f"#print axioms {NAMESPACE}.{result}", file=report)
        print(f"#eval {NAMESPACE}.selector", file=report)
        print(f"#eval {NAMESPACE}.Hook.selector", file=report)
        print(f'#eval IO.FS.writeBinFile "guard.bin" {NAMESPACE}.code', file=report)
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    deps = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"],
                                   cwd=verify.OWNER, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(HERE / ".lake/build/lib/lean"), deps]),
               ELAN_TOOLCHAIN=(verify.OWNER / "lean-toolchain").read_text().strip())
    output = compile_lean(work, env, [*names, "Report"])
    check_axioms = runpy.run_path(str(HERE / "check-proxy.py"))["check_axioms"]
    rest = check_axioms(output, NAMESPACE, results)
    require(rest == selectors, "The proved preview or hook selector differs from Forge")
    require((work / "guard.bin").read_bytes() == image, "Lean checked a different guard image")
    print(f"Checked the {mode} guard certificate, preview and transaction hook against Forge.")
    if owner is not None:
        combined(work, mode, owner, env, check_axioms)


def check(safe_root, prove, owner=None):
    with tempfile.TemporaryDirectory(dir=owner) as tmp:
        images, selectors = deployment(Path(tmp), safe_root)
        if prove:
            verify.prepare_blanc()
            lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
            subprocess.run([lake, "build", "Flat.Store.Model"], cwd=HERE, check=True)
            subprocess.run([lake, "build", "Jaune.KeccakSpec"], cwd=verify.OWNER, check=True)
            for mode, image in images.items():
                lift(Path(tmp) / mode, mode, image, selectors, owner)


def check_combined(owner):
    check(CONTRACTS / SAFE, True, owner)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--safe-root", type=Path, default=CONTRACTS / SAFE,
                        help="local Safe repository containing the pinned gitlink commit")
    parser.add_argument("--lift", action="store_true", help="check both Lean proofs")
    args = parser.parse_args()
    check(args.safe_root, args.lift)
