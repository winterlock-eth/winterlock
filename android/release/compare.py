#!/usr/bin/env python3
"""Compare build.py outputs, including their provenance and generated bindings."""
import argparse
import json
from pathlib import Path
from build import apk_entries, require, sha


def differences(left, right, path=""):
    if isinstance(left, dict) and isinstance(right, dict):
        for key in sorted(left.keys() | right.keys()):
            yield from differences(left.get(key), right.get(key), path + "/" + key)
    elif left != right:
        yield f"{path}: {left} != {right}"


def load(directory):
    meta = json.loads((directory / "build.json").read_text())
    apk = directory / "unsigned.apk"
    actual = sha(apk.read_bytes())
    require(actual == meta["sha256"], f"{apk}: actual SHA-256 {actual} differs from build.json")
    return meta, apk


def compare(first, second):
    left, a = load(first)
    right, b = load(second)
    diffs = list(differences(left, right))
    if a.read_bytes() != b.read_bytes():
        entries = list(differences(apk_entries(a), apk_entries(b), "APK"))
        diffs.extend(entries or ["APK entries match but ZIP structure, timestamps or metadata differ"])
    require(not diffs, "\n".join(diffs))
    print(f'{left["variant"]} {left["commit"]}: identical {left["sha256"]}')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    args = parser.parse_args()
    compare(args.first, args.second)
