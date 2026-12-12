#!/usr/bin/env python3
"""Exercise offline signing with new disposable keys and an explicitly non-release policy."""
import argparse
import json
import os
from pathlib import Path
import secrets
import subprocess
import tempfile

from build import PACKAGES, require, sha
from compare import load
from sign import sign
from verify import verify_bundle


def rehearse(first, second, variant, dest):
    meta, _ = load(first)
    tag = "android-v" + meta["version"]
    dest.mkdir(mode=0o700, parents=True, exist_ok=False)
    public = dest / "rehearsal-public.pem"
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        ks, password, private = tmp / "test.p12", tmp / "test.pass", tmp / "test.pem"
        password.write_text(secrets.token_hex(24) + "\n")
        subprocess.run(["keytool", "-genkeypair", "-alias", "disposable", "-keystore", ks,
                        "-storepass:file", password, "-storetype", "PKCS12", "-keyalg", "RSA",
                        "-keysize", "2048", "-validity", "2", "-dname", "CN=Disposable rehearsal"], check=True)
        der = subprocess.check_output(["keytool", "-exportcert", "-keystore", ks, "-alias", "disposable",
                                       "-storepass:file", password])
        subprocess.run(["openssl", "genpkey", "-algorithm", "Ed25519", "-out", private], check=True)
        subprocess.run(["openssl", "pkey", "-in", private, "-pubout", "-out", public], check=True)
        policy = {"channel": "rehearsal", "metadataKeySha256": sha(public.read_bytes()),
                  "variants": {variant: {"minVersionCode": meta["versionCode"], "certificateSha256": sha(der)}}}
        (dest / "rehearsal-policy.json").write_text(json.dumps(policy, indent=2) + "\n")
        sign(first, second, variant, meta["commit"], tag, ["0.0.0"], dest / "bundle", policy,
             ks, "disposable", password, private, public)
    verify_bundle(dest / "bundle", policy, public, variant, tag)
    require(not private.exists(), "Temporary key cleanup failed")


if __name__ == "__main__":
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=PACKAGES)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rehearse(args.first, args.second, args.variant, args.output)
