"""Generate isolated constructor modules from pinned Blanc sources and fresh Forge bytes.

Place the three project proofs in Local/{Suffix,Lift,Interop}.lean next to this
file. Only generated files live in the destination. Compile MODULES in order
with the same Lean settings as the implementation proof.
"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

SHA256 = "7a4c82bcb3a1f3be501332fad72f2d5db4dda8b3073764608d8337b74a9b6bca"
CHECKER = ("Check", "CheckMem", "MemMap", "StaticcallCapability", "Sound", "CheckFast")
MODULES = (*CHECKER, "Exact", "JumpsFast", "Cert", "Verified", "Suffix", "Lift", "Interop")
NS = "Blanc.Lift.Init.Member"


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Unexpected Blanc source. Check {old!r} before continuing.")
    return text.replace(old, new)


def checker(blanc, module):
    """Use a private namespace so stock owner-evm modules remain importable."""
    text = (blanc / "Blanc/Lift" / f"{module}.lean").read_text()
    if module == "Check":
        text = once(text, "Only these ten", "Only these twelve")
        text = once(text, "  | .reg .iszero,", """  | .reg .shl, .const x :: .const y :: _ => some (y <<< x.toNat)
  | .reg .shr, .const x :: .const y :: _ => some (y >>> x.toNat)
  | .reg .iszero,""")
    if module == "Sound":
        # Two new foldConst cases. The shifts-disabled branch contradicts success.
        i = text.index("  · rcases hframe with _ | ⟨h0, _⟩", text.index("lemma foldConst_run"))
        step = """  · rcases hframe with _ | ⟨h0, _ | ⟨h1, _⟩⟩
    simp only [AVal.Matches] at h0 h1
    subst h0; subst h1
    split at r <;> try contradiction
    exact ⟨_, applyBinary_top r (by simpa only [List.cons_append] using hstack)⟩
"""
        text = text[:i] + step * 2 + text[i:]
    if module == "CheckFast":
        # Keep the jumps checker separate so both checks can use Local.Sound.
        text = once(text, "import Blanc.Lift.Exact", "import Blanc.Lift.Check")
        text = text[:text.index("/-- `jumpsOkNode` with ")] + "end Blanc.Lift\n"
    if module in ("StaticcallCapability", "Sound"):
        # Dot notation would search the original SFunc namespace.
        text = text.replace("(SFunc.next n f).execsSatisfy allowed", "SFunc.execsSatisfy allowed (SFunc.next n f)")
        text = re.sub(r"([fg])\.execsSatisfy allowed", r"SFunc.execsSatisfy allowed \1", text)
        text = re.sub(r"f\.execsSatisfy \(fun _ => (true|false)\)", r"SFunc.execsSatisfy (fun _ => \1) f", text)
    text = once(text, "namespace Blanc.Lift\n", "namespace Blanc.Lift.Init\n")
    return once(text, "end Blanc.Lift\n", "end Blanc.Lift.Init\n")


def generate(work, blanc, creation, runtime, init_pin, package="Local"):
    """creation is FlatMember.bytecode. init_pin includes seven ABI words."""
    if not creation.endswith(runtime) or creation != init_pin[:-224]:
        raise ValueError("FlatMember init code, runtime or pinned arguments drifted")
    prefix = creation[:-len(runtime)]
    if hashlib.sha256(prefix).hexdigest() != SHA256:
        raise ValueError("FlatMember constructor changed")
    work = Path(work).resolve()
    blanc = Path(blanc).resolve()
    out = work.joinpath(*package.split("."))
    out.mkdir(parents=True, exist_ok=True)
    target = work / "member-lift"
    target.mkdir(exist_ok=True)
    def write(module, text):
        for name in CHECKER:
            text = text.replace(f"import Blanc.Lift.{name}\n", f"import {package}.{name}\n")
        text = text.replace("import Local.", f"import {package}.")
        text = text.replace(f"import {NS}.Cert", f"import {package}.Cert")
        (out / f"{module}.lean").write_text(text)
    for module in CHECKER:
        write(module, checker(blanc, module))
    # Share the stock exact execution semantics. Only the part reasoning
    # about the extended abstract transfer needs a private namespace.
    exact = (blanc / "Blanc/Lift/Exact.lean").read_text()
    tail = exact[exact.index("/-! ## The jumpability certificate -/"):]
    write("Exact", "import Local.Sound\nimport Blanc.Lift.Exact\n\nnamespace Blanc.Lift.Init\n"
          "open Jaune AbstractStackSafety\n\n" + once(tail, "end Blanc.Lift\n", "end Blanc.Lift.Init\n"))
    fast = (blanc / "Blanc/Lift/CheckFast.lean").read_text()
    jumps = fast[fast.index("/-- `jumpsOkNode` with "):fast.index("/-! ## The memory-tracking checkers")]
    write("JumpsFast", "import Local.CheckFast\nimport Local.Exact\n\nnamespace Blanc.Lift.Init\n"
          "open Jaune\n\n" + jumps + "\nend Blanc.Lift.Init\n")
    # Python only proposes a tree. The kernel checks it against the actual bytes.
    lift = (blanc / "scripts/lift/lift.py").read_text()
    lift = once(lift, "FOLD2 = {", """FOLD2 = {
    0x1b: lambda x,y: y << x if x < 256 else 0,
    0x1c: lambda x,y: y >> x if x < 256 else 0,""")
    lift = once(lift, "0x17, 0x1c, 0x20", "0x17, 0x1b, 0x1c, 0x20")
    (target / "lift.py").write_text(lift)
    (target / "image.hex").write_text(prefix.hex() + "\n")
    subprocess.run([sys.executable, "-I", "-B", "lift.py", "--fold", "--blanc-root", blanc,
                    "--hex", "image.hex", "--sha256", SHA256, "--namespace", NS,
                    "--cert-out", "Cert.lean", "--check-out", "Verified.lean",
                    "--report-dir", target], cwd=target, check=True)
    for module in ("Cert", "Verified"):
        write(module, (target / f"{module}.lean").read_text())
    for module in ("Suffix", "Lift", "Interop"):
        write(module, (Path(__file__).parent / "Local" / f"{module}.lean").read_text())


def fixture(work, init_pin, material):
    """Export the Lean creation image for an independent byte comparison."""
    if len(material) != 32:
        raise ValueError("The member example must use one 32-byte material word")
    args = init_pin[-224:]
    words = [int.from_bytes(args[i:i + 32], "big") for i in range(0, 224, 32)]
    if words[6] != 0:
        raise ValueError("The initial member profile must be reusable")
    fields = ", ".join(str(x) for x in words[1:6])
    pk = int.from_bytes(material, "big")
    (work / "FlatV/Fixture.lean").write_text(f"""import FlatV.InitArgs
open Blanc.Lift.Init.Member
def fixtureProfile : Flat.Storage.Profile := ⟨{fields}, false⟩
#eval IO.FS.writeBinFile "creation.bin" (creation (args fixtureProfile {pk}))
""")
