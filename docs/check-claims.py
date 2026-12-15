#!/usr/bin/env python3
"""Checks that what docs/claims.md cites exists: every path, and every theorem, test or function it names.

The page names things in backticks. A name with a slash or a file extension is a path: it must exist from the
repository's root, or end a tracked path (the page often names a file once with its folder, then alone). Any other
name must be defined somewhere in the code: a Lean theorem or definition, a Rust or Python function, a Solidity
function or contract, a TypeScript function or test, a Kotlin class. Lean names may carry their
namespace (`Flash.restart_finds`).
Names of external projects and commands belong in ordinary prose. Relative Markdown links along the deployment path must resolve to tracked files
or folders. Check section links against the simple Markdown headings used in these guides.

usage: python3 docs/check-claims.py      exit status 1 if anything cited is missing
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAGE = os.path.join(ROOT, "docs", "claims.md")

DEFINES = r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|fn|function|contract|interface|library|struct|enum|class|const|type|it|test)"


def git(*args):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True).stdout


def is_path(token):
    return "/" in token or re.search(r"\.(sol|rs|ts|tsx|py|lean|md|json|hex|kt|sh|yml|toml)$", token) is not None


def path_exists(token, tracked):
    path = token.rstrip("/")
    if os.path.exists(os.path.join(ROOT, path)):
        return True
    return any(t == path or t.endswith("/" + path) or ("/" + path + "/") in ("/" + t) for t in tracked)


def defined(name):
    last = name.split(".")[-1]
    # the definition keyword, then optionally a namespace and quotes (tests named by a string), then the name
    pattern = DEFINES + r"""\s*[('"`]?\s*(?:[A-Za-z_][\w]*\.)*""" + re.escape(last) + r"\b"
    out = git("grep", "-l", "-P", pattern, "--", "*.lean", "*.rs", "*.sol", "*.ts", "*.py", "*.kt", ":!*/.lake/*")
    return bool(out.strip())


def main():
    page = open(PAGE).read()
    tokens = sorted(set(re.findall(r"`([^`\n]+)`", page)))
    tracked = git("ls-files").splitlines()
    missing = []
    checked = 0
    for t in tokens:
        if is_path(t):
            checked += 1
            if not path_exists(t, tracked):
                missing.append(("path", t))
        elif re.fullmatch(r"[A-Za-z_][\w.]*", t) and not re.fullmatch(r"0x[0-9a-fA-F]+", t):
            checked += 1
            if not defined(t):
                missing.append(("name", t))
    guides = ("README.md", "contracts/README.md", "contracts/FLAT-DEPLOYMENT.md",
              "docs/README.md", "docs/production.md", "docs/flat-release-evidence.md",
              "docs/claims.md", "docs/companion.md", "docs/erc8499-recovery.md")
    for guide in guides:
        source = os.path.join(ROOT, guide)
        with open(source) as f:
            links = set(re.findall(r"\]\(([^ )]+)\)", f.read()))
        for link in sorted(links):
            if "://" in link or link.startswith("mailto:"):
                continue
            checked += 1
            path, _, section = link.partition("#")
            dest = os.path.normpath(os.path.join(os.path.dirname(source), path)) if path else source
            target = os.path.relpath(dest, ROOT)
            if os.path.isdir(dest) and any(t.startswith(target + "/") for t in tracked):
                continue
            if target not in tracked or not os.path.isfile(dest):
                missing.append(("link", f"{guide} -> {link}"))
            elif section and target.endswith(".md"):
                with open(dest) as f:
                    headings = re.findall(r"^#+ (.+)$", f.read(), re.MULTILINE)
                if section not in {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}:
                    missing.append(("section", f"{guide} -> {link}"))
    for kind, t in missing:
        print(f"MISSING {kind}: {t}")
    print(f"Claims and release evidence: {checked} paths, names and links checked, {len(missing)} missing")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
