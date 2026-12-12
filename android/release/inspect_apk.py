#!/usr/bin/env python3
"""Check the package actually shipped, including permissions from merged manifests."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from build import TOOLS, PACKAGES, require
from compare import load


def inspect(apk, variant, version, code, *, debug=False):
    aapt = Path(os.environ["ANDROID_HOME"]) / "build-tools" / TOOLS["buildTools"] / "aapt"
    out = subprocess.check_output([aapt, "dump", "badging", apk], text=True)
    package = PACKAGES[variant]
    header = dict(re.findall(r"(\w+)='([^']*)'", out.splitlines()[0]))
    require(header.get("name") == package, f"Unexpected application ID in {apk}")
    require(header.get("versionName") == version and header.get("versionCode") == str(code),
            f"Wrong version in {apk}")
    require(("application-debuggable" in out) == debug, f"Wrong debug flag in {apk}")
    permissions = set(re.findall(r"^uses-permission[^:]*: name='([^']+)'", out, re.MULTILINE))
    require(permissions == {"android.permission.CAMERA", package + ".DYNAMIC_RECEIVER_NOT_EXPORTED_PERMISSION"},
            f"Unexpected permissions in {apk}: {sorted(permissions)}")
    print(f"{package} {version} ({code}) permissions OK, debug={debug}")


def check_build(directory, variant, commit):
    meta, apk = load(directory)
    require(meta["commit"] == commit and meta["variant"] == variant and meta["tools"] == TOOLS,
            "Build provenance does not match the requested candidate")
    require(meta["package"] == PACKAGES[variant] and meta["bytes"] == apk.stat().st_size,
            "Package name or file size does not match build metadata")
    inspect(apk, variant, meta["version"], meta["versionCode"])
    return meta, apk


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("variant", choices=PACKAGES)
    parser.add_argument("commit")
    args = parser.parse_args()
    check_build(args.directory, args.variant, args.commit)
