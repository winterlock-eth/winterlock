#!/usr/bin/env python3
"""Offline signing. Only the CLI reads the production policy. Never publish from this machine."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from build import HERE, PACKAGES, TOOLS, read, require, sha
from compare import compare
from inspect_apk import check_build
from verify import verify_apk, verify_bundle


def sign(first, independent, variant, commit, tag, extensions, destination, policy,
         keystore, alias, password_file, metadata_private, metadata_public):
    require(not destination.exists(), f"Output exists: {destination}")
    require(not first.samefile(independent), "Supply two separate builds")
    compare(first, independent)
    record, unsigned = check_build(first, variant, commit)
    version, code = record["version"], record["versionCode"]
    require(re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:-testnet\.[0-9]+)?", version)
            and ("-testnet." in version) == (variant == "testnet"), "Unexpected version or variant")
    require(tag == f"android-v{version}", "Reviewed tag does not match package version")
    require(extensions and all(re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:-testnet\.[0-9]+)?", v)
                               for v in extensions), "Specify tested compatible extension versions")
    trust = policy["variants"][variant]
    require(code >= trust["minVersionCode"], "Stale version code")
    cert = trust["certificateSha256"]
    require(cert and sha(metadata_public.read_bytes()) == policy["metadataKeySha256"],
            "Missing or unexpected trust pins")
    require(not keystore.samefile(metadata_private), "The manifest key must be independent")
    certificate = subprocess.check_output(["keytool", "-exportcert", "-keystore", keystore,
                                            "-alias", alias, "-storepass:file", password_file])
    require(sha(certificate) == cert, "Unexpected signing certificate, stopping before signing")
    bt = Path(os.environ["ANDROID_HOME"]) / "build-tools" / TOOLS["buildTools"]
    name = f"winterlock-signer-{variant}-{version}.apk"
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        stage = Path(tmp) / "bundle"
        stage.mkdir()
        aligned = Path(tmp) / "aligned.apk"
        signed = stage / name
        subprocess.run([bt / "zipalign", "-P", "16", "4", unsigned, aligned], check=True)
        subprocess.run([bt / "apksigner", "sign", "--ks", keystore, "--ks-key-alias", alias,
                        "--ks-pass", "file:" + str(password_file), "--alignment-preserved", "true",
                        "--v1-signing-enabled", "true", "--v2-signing-enabled", "true",
                        "--v3-signing-enabled", "true", "--v4-signing-enabled", "false",
                        "--out", signed, aligned], check=True)
        verify_apk(signed, variant, version, code, cert)
        digest = sha(signed.read_bytes())
        manifest = {
            "schema": 1, "channel": policy["channel"], "variant": variant,
            "package": PACKAGES[variant], "tag": tag, "commit": commit,
            "version": version, "versionCode": code, "file": name, "size": signed.stat().st_size,
            "sha256": digest, "unsignedSha256": record["sha256"], "certificateSha256": cert,
            "tools": record["tools"], "compatibleExtensions": extensions,
        }
        metadata = stage / "release.json"
        metadata.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        (stage / "SHA256SUMS").write_text(f"{digest}  {name}\n")
        subprocess.run(["openssl", "pkeyutl", "-sign", "-rawin", "-inkey", metadata_private,
                        "-in", metadata, "-out", stage / "release.json.sig"], check=True)
        verify_bundle(stage, policy, metadata_public, variant, tag)
        # Exclusive creation prevents a second release from replacing an existing version.
        destination.mkdir()
        for artifact in stage.iterdir():
            shutil.move(artifact, destination / artifact.name)
    print(f"Verified {policy['channel']} bundle in {destination}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variant", choices=PACKAGES)
    parser.add_argument("tag")
    parser.add_argument("candidate", type=Path)
    parser.add_argument("independent", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--extension", action="append", required=True, help="Tested extension version")
    args = parser.parse_args()
    require(re.fullmatch(r"android-v[0-9]+\.[0-9]+\.[0-9]+(?:-testnet\.[0-9]+)?", args.tag),
            "Expected android-v<version>")
    commit = read("git", "rev-parse", "--verify", f"refs/tags/{args.tag}^{{commit}}")
    require(commit == read("git", "rev-parse", "HEAD") and not read("git", "status", "--porcelain"),
            "Check out the reviewed tag in a clean tree")
    policy = json.loads((HERE / "policy.json").read_text())
    require(policy["channel"] == "release" and policy["metadataKeySha256"]
            and policy["variants"][args.variant]["certificateSha256"],
            "Release disabled until the signing identities are pinned in policy.json")
    required = ("WINTERLOCK_ANDROID_KEYSTORE", "WINTERLOCK_ANDROID_PASS_FILE",
                "WINTERLOCK_METADATA_PRIVATE", "WINTERLOCK_METADATA_PUBLIC")
    for name in required:
        require(os.environ.get(name), f"Set {name} to the offline file path")
    keystore, password, private, public = (Path(os.environ[name]) for name in required)
    alias = "winterlock-admin" if args.variant == "admin" else "winterlock-signer-testnet"
    sign(args.candidate, args.independent, args.variant, commit, args.tag, args.extension,
         args.output, policy, keystore, alias, password, private, public)


if __name__ == "__main__":
    main()
