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

    def test_preview_has_no_apks(self):
        site.render(self.root, None, preview=True)
        page = (self.root / "signer/index.html").read_text()
        self.assertIn("Downloads are disabled", page)
        self.assertNotIn('class="download"', page)
        self.assertFalse((self.root / "signer/downloads").exists())

    def test_missing_approved_bundle_stops_assembly(self):
        source = self.root / "templates"
        source.mkdir()
        (source / "manifest-key.pem").write_text("fixture")
        (source / "index.html").write_text("<!-- RELEASES -->")
        (source / "releases.json").write_text(json.dumps([{"variant":"admin","tag":"android-v0.4.0"}]))
        with patch.object(site, "SITE", source), self.assertRaisesRegex(SystemExit, "SIGNER_BUNDLES"):
            site.render(self.root, None)
        self.assertFalse((self.root / "signer").exists())

    def test_existing_and_launch_layout(self):
        old = f"{site.REPO}/releases/tag/{site.LEGACY_TAG}"
        for route in ["extension", "hardware-wallet"]:
            page = self.root / route / "index.html"
            page.parent.mkdir()
            page.write_text(f'<a href="{old}">Android admin app</a>')
        site.navigation(self.root)
        self.assertIn('href="../signer/"', page.read_text())
        ext = self.root / "extension/index.html"
        self.assertIn('href="../signer/"', ext.read_text())
        ext.write_text('<a href="../hardware-wallet/#experiments">Compare offline signing options →</a>')
        site.navigation(self.root)
        self.assertIn('href="../signer/"', ext.read_text())
