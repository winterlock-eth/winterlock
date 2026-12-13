#!/usr/bin/env python3
"""Compare both public mirrors to an already verified local release, without credentials."""
import argparse
import json
from pathlib import Path
import tempfile
from urllib.parse import urlparse
from urllib.request import urlopen
from build import HERE, PACKAGES, require
from verify import verify_bundle


def check(local, variant, tag, public_key, site):
    policy = json.loads((HERE / "policy.json").read_text())
    require(policy["channel"] == "release", "Only published releases can be checked")
    manifest = verify_bundle(local, policy, public_key, variant, tag)
    origin = urlparse(site)
    require(origin.scheme == "https" and origin.hostname and not origin.username
            and not origin.query and not origin.fragment, "Supply the HTTPS download base URL")
    for base in (site.rstrip("/"), "https://github.com/winterlock-eth/winterlock/releases/download"):
        with tempfile.TemporaryDirectory() as work:
            for name in ("release.json", "release.json.sig", "SHA256SUMS", manifest["file"]):
                expected = (local / name).read_bytes()
                with urlopen(f"{base}/{tag}/{name}", timeout=60) as response:
                    require(urlparse(response.geturl()).scheme == "https", "Insecure redirect")
                    received = response.read(len(expected) + 1)
                require(received == expected, f"Mirror differs at {base}/{tag}/{name}")
                (Path(work) / name).write_bytes(received)
            verify_bundle(Path(work), policy, public_key, variant, tag)
        print(f"Verified mirror {base}/{tag}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("variant", choices=PACKAGES)
    parser.add_argument("tag")
    parser.add_argument("public_key", type=Path)
    parser.add_argument("site", help="HTTPS path to the parent of the tag directory")
    args = parser.parse_args()
    check(args.directory, args.variant, args.tag, args.public_key, args.site)
