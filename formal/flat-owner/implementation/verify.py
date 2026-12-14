"""Generate Blanc's certificate for the exact FlatSafeOwner returned by Forge.

The untrusted producer is pinned by owner-evm. Rebuild all of its output
in a fresh directory, with no imported FlatV artifacts from previous runs.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FLAT = HERE.parent
OWNER = FLAT.parent / "owner-evm"
BLANC = OWNER / ".lake/packages/blanc"
NAMESPACE = "Blanc.Lift.FlatSafeOwner"
SHA256 = "a8b82e83e6ac3a7c63e22bc7ecee8b65996d6271fcedb12e8e98eae9e3e28af1"
RESULTS = ["code_size", "cert_execs_staticcall", "cert_check", "jumps_ok", "lifted", "member_run"]
PARTS = 3


def generate(runtime, work):
    if hashlib.sha256(runtime).hexdigest() != SHA256:
        raise SystemExit("FlatSafeOwner runtime changed. Review the proof target before changing its pin.")
    src = work / "FlatV"
    src.mkdir()
    image = work / "runtime.hex"
    image.write_text(runtime.hex() + "\n")
    subprocess.run([
        sys.executable, "-I", "-B", BLANC / "scripts/lift/lift.py", "--blanc-root", BLANC,
        "--hex", image, "--sha256", SHA256, "--namespace", NAMESPACE,
        "--cert-out", src / "Cert.lean", "--check-out", src / "Check.lean",
        "--report-dir", work, "--check-ranges", "600", "--check-fuse-jumps",
        "--check-parts", str(PARTS),
    ], cwd=work, check=True)
    # Keep generated modules out of the dependency checkout. The regular
    # owner-evm build does not need Blanc's optional range checker.
    for path in src.glob("Check*.lean"):
        text = path.read_text().replace(f"import {NAMESPACE}.", "import FlatV.")
        path.write_text(text.replace("import Blanc.Lift.CheckRange\n", "import FlatV.Range\n"))
    shutil.copyfile(BLANC / "Blanc/Lift/CheckRange.lean", src / "Range.lean")
    shutil.copyfile(FLAT / "proxy/Forward.lean", src / "Forward.lean")
    for name in ("Calls", "Execution", "Lift", "Dispatch"):
        shutil.copyfile(HERE / f"{name}.lean", src / f"{name}.lean")


def check_files(work, runtime, selectors, env, check_axioms):
    lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"

    def compile_module(name):
        print(f"Checking FlatV.{name}", flush=True)
        args = [lean, "-j2", "-s32768", "-DmaxRecDepth=4096", "-DmaxHeartbeats=3000000",
                "-o", f"FlatV/{name}.olean", f"FlatV/{name}.lean"]
        result = subprocess.run(args, cwd=work, env=env, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout or f"Lean failed for {name} ({result.returncode})")
        return result.stdout

    for name in ("Cert", "Forward", "Calls", "Execution", "Range", "CheckTries"):
        compile_module(name)
    # A range covers at most 600 tree nodes. Bound peak RAM on CI runners.
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, [f"CheckPart{i}" for i in range(PARTS)]))
    compile_module("Check")
    output = compile_module("Lift")
    extra = check_axioms(output, NAMESPACE, RESULTS)
    if extra:
        raise SystemExit(f"Unexpected Lean output: {extra[:3]}")
    if (work / "implementation.bin").read_bytes() != runtime:
        raise SystemExit("The Lean implementation image differs from the deployed implementation.")
    verify_dispatch(compile_module("Dispatch"), selectors, check_axioms)
    print(f"Checked {len(RESULTS)} FlatSafeOwner lift results and {len(selectors)} selectors. All {len(runtime)} bytes match. "
          "The authority refinement remains open.")


def verify_dispatch(output, selectors, check_axioms):
    lines = check_axioms(output, NAMESPACE, ["selector_cases"])
    if json.loads(" ".join(lines)) != selectors:
        raise SystemExit("The proved selector list differs from the compiled interface.")


def verify(runtime, selectors, check_axioms):
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    deps = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=OWNER, text=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        generate(runtime, work)
        paths = os.pathsep.join([tmp, str(FLAT / ".lake/build/lib/lean"), deps])
        env = dict(os.environ, LEAN_PATH=paths, ELAN_TOOLCHAIN=(OWNER / "lean-toolchain").read_text().strip())
        check_files(work, runtime, selectors, env, check_axioms)
