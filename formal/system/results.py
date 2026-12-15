#!/usr/bin/env python3
"""Regenerate the short signing-log searches, including expected counterexamples."""

from pathlib import Path
import hashlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SEARCH = ROOT / ".lake/build/bin/search"
REPORT = ROOT / "RESULTS.md"
# Minimum known trace length. None means no witness within the bound.
CASES = {
    "ot-plain": None,
    "ot-rollback": None,
    "ot-rollback-refused": 6,
    "ot-rollback-refused-nowire": None,
    "ot-rollback-lost": 6,
    "ot-rollback-relayer-only": 6,
    "ot-copy": 5,
    "ot-rollback-no-check": 6,
}


def build():
    sha = hashlib.sha256()
    for path in sorted([*ROOT.glob("SysModel/*.lean"), ROOT / "../device/Device/OneTime.lean",
                        ROOT / "lakefile.lean", ROOT / "lean-toolchain"]):
        sha.update(path.relative_to(ROOT).as_posix().encode() + b"\0" + path.read_bytes() + b"\0")
    rows = ["# One-time signing log search", "", f"Model SHA-256 `{sha.hexdigest()}`.",
            "These bounded searches cover two nonces and two transactions per nonce. "
            "An absent witness through seven steps gives no guarantee for longer runs. "
            "See the [model and assumptions](README.md).", "",
            "| Scenario | States | First conflicting disclosure |", "| --- | ---: | --- |"]
    traces = []
    for case, expected in CASES.items():
        out = subprocess.run([SEARCH, case, "7", "1000000"], text=True, capture_output=True, check=True).stdout
        count = re.search(r"^(\d+) states to depth 7\b", out, re.M)
        hit = re.search(r"^COUNTEREXAMPLE: .*?\(depth (\d+)\)$", out, re.M)
        if not count or (int(hit[1]) if hit else None) != expected or (not hit and "\nholds: " not in out):
            raise SystemExit(f"Unexpected result for {case}\n{out}")
        result = f"Step {expected}" if hit else "None found"
        rows.append(f"| `{case}` | {int(count[1]):,} | {result} |")
        if hit:
            trace = out[hit.end():].strip()
            if len(trace.splitlines()) != expected:
                raise SystemExit(f"Incomplete witness for {case}")
            traces += ["", f"## {case}", "", "```text", trace, "```"]
    return "\n".join(rows + traces) + "\n"


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: results.py [--check]")
    report = build()
    if sys.argv[1:]:
        if REPORT.read_text() != report:
            raise SystemExit("Rebuild search and review results.py output")
    else:
        REPORT.write_text(report)
    print(f"Checked {len(CASES)} searches, including replayed counterexamples.")
