import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import signer_site as site


class Site(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_status_only(self):
        site.render(self.root)
        dest = self.root / "signer"
        self.assertEqual(list(dest.iterdir()), [dest / "index.html"])
        page = (dest / "index.html").read_text()
        self.assertIn("Signing is disabled", page)
        self.assertNotRegex(page, r"(?i)href=[^>]+(\.apk|/releases/|downloads/)")
        with self.assertRaisesRegex(SystemExit, "Output exists"):
            site.render(self.root)

    def test_pins_cannot_enable_downloads(self):
        pin = {"variant": "admin", "tag": "android-v0.4.0"}
        (self.root / "releases.json").write_text(json.dumps([pin]))
        with patch.object(site, "SITE", self.root), self.assertRaisesRegex(SystemExit, "disabled"):
            site.render(self.root)
        self.assertFalse((self.root / "signer").exists())

    def test_missing_approved_bundle_stops_staging(self):
        pin = {"variant": "admin", "tag": "android-v0.4.0"}
        with self.assertRaisesRegex(SystemExit, "SIGNER_BUNDLES"):
            site.stage(pin, None, self.root, {}, None)
        self.assertFalse((self.root / "downloads").exists())

    def test_stage_rejects_mismatched_pin(self):
        tag = "android-v0.4.0"
        pin = {"variant": "admin", "tag": tag, "sha256": "expected", "commit": "commit"}
        bundle = self.root / tag
        bundle.mkdir()
        for name in ("release.json", "release.json.sig", "SHA256SUMS", "winterlock-signer-admin-0.4.0.apk"):
            (bundle / name).write_text("fixture")
        with patch.object(site, "verify_bundle", return_value={**pin, "sha256": "other"}), \
                self.assertRaisesRegex(SystemExit, "differs from"):
            site.stage(pin, self.root, self.root / "stage", {}, None)
