#!/usr/bin/env python3
"""Assemble the diagnostic status page. Release bundles cannot be published."""
import argparse
import json
from pathlib import Path
import re
import shutil

from build import HERE, PACKAGES, require
from verify import member, unique_object, verify_bundle

SITE = HERE.parent / "site"


def stage(pin, bundles, dest, policy, key):
    tag, variant = pin["tag"], pin["variant"]
    require(variant in PACKAGES and re.fullmatch(r"android-v\d+\.\d+\.\d+(?:-testnet\.\d+)?", tag),
            "Invalid release selection")
    require(bundles is not None, "Set SIGNER_BUNDLES to the approved download directory")
    folder = dest / "downloads" / tag
    folder.mkdir(parents=True)
    # Copy only the expected files. Verify the exact bytes that will be served.
    for name in ("release.json", "release.json.sig", "SHA256SUMS",
                 f'winterlock-signer-{variant}-{tag.removeprefix("android-v")}.apk'):
        shutil.copyfile(member(bundles / tag, name), folder / name)
    manifest = verify_bundle(folder, policy, key, variant, tag)
    require(manifest["commit"] == pin["commit"] and manifest["sha256"] == pin["sha256"],
            "Release differs from the publication approval")
    return manifest


def render(output):
    pins = json.loads((SITE / "releases.json").read_text(), object_pairs_hook=unique_object)
    require(pins == [], "Android downloads are disabled")
    destination = output / "signer"
    require(not destination.exists(), f"Output exists: {destination}")
    destination.mkdir()
    shutil.copyfile(SITE / "index.html", destination / "index.html")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    render(parser.parse_args().out)
