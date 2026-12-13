#!/usr/bin/env python3
"""Check a signed Signer release against independent pins and an expected tag."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from build import HERE, PACKAGES, TOOLS, require, sha
from inspect_apk import inspect

VERSION = re.compile(r"[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?")
SHA256 = re.compile(r"[0-9a-f]{64}")


def verify_apk(apk: Path, variant: str, version: str, code: int, cert: str) -> None:
    require(isinstance(cert, str) and SHA256.fullmatch(cert), "Missing signing certificate pin")
    tools = Path(os.environ["ANDROID_HOME"]) / "build-tools" / TOOLS["buildTools"]
    report = subprocess.check_output(
        [tools / "apksigner", "verify", "--verbose", "--print-certs", apk], text=True)
    require(re.findall(r"^Number of signers: (\d+)$", report, re.M) == ["1"], "Expected one APK signer")
    digests = re.findall(r"^Signer #[0-9]+ certificate SHA-256 digest: (\S+)$", report, re.M)
    require(digests == [cert], "Unexpected APK signing certificate")
    for scheme in (1, 2, 3):
        require(re.search(rf"^Verified using v{scheme} scheme \([^)]+\): true$", report, re.M),
                f"APK signature scheme v{scheme} missing")
    subprocess.run([tools / "zipalign", "-c", "-P", "16", "4", apk], check=True)
    inspect(apk, variant, version, code)


def member(directory, name):
    path = directory / name
    require(not path.is_symlink() and path.is_file(), f"Expected a regular file for {name}")
    return path


def unique_object(pairs):
    require(len(pairs) == len(dict(pairs)), "Repeated release metadata field")
    return dict(pairs)


def authenticated_manifest(directory, public_key, expected_hash):
    key = public_key.read_bytes()
    require(sha(key) == expected_hash, "Missing or incorrect manifest public key pin")
    # OpenSSL requires a seekable input for Ed25519. Verify exactly the bytes
    # read here before interpreting any metadata, including the APK filename.
    raw = member(directory, "release.json").read_bytes()
    signature = member(directory, "release.json.sig").read_bytes()
    require(len(signature) == 64, "Invalid Ed25519 signature length")
    with TemporaryDirectory() as tmp:
        pm, data, sig = (Path(tmp) / s for s in ("public.pem", "manifest", "signature"))
        pm.write_bytes(key)
        data.write_bytes(raw)
        sig.write_bytes(signature)
        der = subprocess.check_output(["openssl", "pkey", "-pubin", "-in", pm, "-outform", "DER"])
        # RFC 8410 SubjectPublicKeyInfo with id-Ed25519 and a 32-byte public key.
        require(len(der) == 44 and der.startswith(bytes.fromhex("302a300506032b6570032100")),
                "Expected an Ed25519 public key")
        subprocess.run(["openssl", "pkeyutl", "-verify", "-rawin", "-pubin", "-inkey", pm,
                        "-in", data, "-sigfile", sig], check=True, stdout=subprocess.DEVNULL)
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)


def verify_bundle(directory: Path, policy: dict, public_key: Path, variant: str, tag: str) -> dict:
    require(variant in PACKAGES, "Unknown package variant")
    require(policy["channel"] in ("release", "rehearsal"), "Unknown policy channel")
    pins = policy["variants"][variant]
    manifest = authenticated_manifest(directory, public_key, policy["metadataKeySha256"])
    require(type(manifest["schema"]) is int and manifest["schema"] == 1, "Unknown manifest schema")
    require(manifest["channel"] == policy["channel"], "Unexpected release channel")
    require(manifest["variant"] == variant and manifest["package"] == PACKAGES[variant],
            "Unexpected variant or application ID")
    version, code = manifest["version"], manifest["versionCode"]
    require(VERSION.fullmatch(version) and manifest["tag"] == tag == f"android-v{version}",
            "Unexpected version or tag")
    floor = pins["minVersionCode"]
    require(type(code) is int and type(floor) is int and code >= floor > 0, "Invalid or stale version code")
    require(re.fullmatch(r"[0-9a-f]{40}", manifest["commit"]), "Expected a full Git commit ID")
    require(manifest["tools"] == TOOLS, "Unexpected toolchain")
    extensions = manifest["compatibleExtensions"]
    require(isinstance(extensions, list) and extensions and all(VERSION.fullmatch(v) for v in extensions),
            "Expected compatible extension versions")
    cert = pins["certificateSha256"]
    require(manifest["certificateSha256"] == cert, "Unexpected certificate in manifest")
    name = f"winterlock-signer-{variant}-{version}.apk"
    require(manifest["file"] == name, "Unexpected APK filename")
    apk = member(directory, name)
    require(type(manifest["size"]) is int and apk.stat().st_size == manifest["size"] > 0,
            "Incorrect APK size")
    digest = sha(apk.read_bytes())
    require(digest == manifest["sha256"] and SHA256.fullmatch(manifest["unsignedSha256"]),
            "Incorrect APK digest or malformed unsigned digest")
    require(member(directory, "SHA256SUMS").read_bytes() == f"{digest}  {name}\n".encode(),
            "Checksum file differs from the signed manifest")
    verify_apk(apk, variant, version, code, cert)
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("variant", choices=PACKAGES)
    parser.add_argument("tag", help="Expected release tag from a trusted source")
    parser.add_argument("public_key", type=Path)
    args = parser.parse_args()
    try:
        trusted = json.loads((HERE / "policy.json").read_text(), object_pairs_hook=unique_object)
        require(trusted["channel"] == "release", "The CLI requires a release policy")
        result = verify_bundle(args.directory, trusted, args.public_key, args.variant, args.tag)
        print(f'Verified {result["file"]} {result["sha256"]}')
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"Verification failed: {error}") from None
