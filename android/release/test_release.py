"""Use throwaway Ed25519 keys. APK signature checks run in the full rehearsal."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from build import TOOLS, sha
from verify import verify_bundle, unique_object


class Metadata(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.public = self.root / "public.pem"
        self.key = self.root / "key.pem"
        subprocess.run(["openssl", "genpkey", "-algorithm", "Ed25519", "-out", self.key], check=True)
        subprocess.run(["openssl", "pkey", "-in", self.key, "-pubout", "-out", self.public], check=True)
        self.policy = {"channel": "rehearsal", "metadataKeySha256": sha(self.public.read_bytes()),
                       "variants": {"admin": {"minVersionCode": 4, "certificateSha256": "1" * 64}}}
        self.tag = "android-v0.4.0"
        self.apk = self.root / "winterlock-signer-admin-0.4.0.apk"
        self.apk.write_bytes(b"fixture")
        digest = sha(self.apk.read_bytes())
        self.document = dict(schema=1, channel="rehearsal", variant="admin", package="eth.winterlock.admin",
                             version="0.4.0", versionCode=4, tag=self.tag, tools=TOOLS, commit="0" * 40,
                             compatibleExtensions=["0.4.0"], file=self.apk.name, size=7, sha256=digest,
                             certificateSha256="1" * 64, unsignedSha256="2" * 64)
        self.manifest = self.root / "release.json"
        self.checksum = self.root / "SHA256SUMS"
        self.checksum.write_text(f"{digest}  {self.apk.name}\n")
        self.sign()

    def sign(self):
        self.manifest.write_text(json.dumps(self.document))
        subprocess.run(["openssl", "pkeyutl", "-sign", "-rawin", "-inkey", self.key, "-in", self.manifest,
                        "-out", self.root / "release.json.sig"], check=True)

    def verify(self):
        with patch("verify.verify_apk") as apk_check:
            value = verify_bundle(self.root, self.policy, self.public, "admin", self.tag)
            apk_check.assert_called_once()
            return value

    def test_valid(self):
        self.assertEqual(self.verify(), self.document)

    def test_identity(self):
        self.policy["metadataKeySha256"] = "0" * 64
        with self.assertRaisesRegex(SystemExit, "pin"):
            self.verify()

    def test_no_rehearsal_as_release(self):
        self.policy["channel"] = "release"
        with self.assertRaisesRegex(SystemExit, "channel"):
            self.verify()

    def test_forged_bytes(self):
        self.manifest.write_bytes(self.manifest.read_bytes() + b" ")
        with self.assertRaises(subprocess.CalledProcessError):
            self.verify()

    def test_duplicate_fields(self):
        with self.assertRaises(SystemExit):
            json.loads('{"versionCode":4,"versionCode":3}', object_pairs_hook=unique_object)

    def test_wrong_version_or_package_even_when_signed(self):
        for key, bad in [("versionCode", 3), ("variant", "testnet"), ("package", "wrong"),
                         ("file", "../fixture.apk"), ("tag", "android-v0.3.0"), ("certificateSha256", "9"*64)]:
            with self.subTest(key=key), patch.dict(self.document, {key: bad}):
                self.sign()
                with self.assertRaises(SystemExit):
                    self.verify()

    def test_checksum_file(self):
        self.checksum.write_text("changed")
        with self.assertRaisesRegex(SystemExit, "Checksum"):
            self.verify()

    def test_altered_apk(self):
        self.apk.write_bytes(b"changed")
        with self.assertRaisesRegex(SystemExit, "digest"):
            self.verify()
