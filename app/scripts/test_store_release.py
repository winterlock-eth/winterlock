import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import store_release as release


class StoreReleaseTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.commit = "a" * 40
        self.manifest = {
            "manifest_version": 3, "version": "0.4.0", "version_name": "0.4.0 (aaaaaaaaaaaa)",
            "side_panel": {"default_path": "index.html"}, "background": {"service_worker": "background.js"},
        }

    def validate(self, ids=None, extra=(), **changes):
        path = self.root / "store.zip"
        with zipfile.ZipFile(path, "w") as archive:
            for name in ("index.html", "background.js", *extra):
                archive.writestr(name, name)
            archive.writestr("manifest.json", json.dumps({**self.manifest, **changes}))
            archive.writestr("networks.json", json.dumps({"ids": ids or [], "mainnets": [], "testnets": []}))
        return release.validate(path, "0.4.0", self.commit, False)

    def test_require_committed_disabled_store_manifest(self):
        self.assertIn("index.html", self.validate())
        for bad in ({"key": "local"}, {"version_name": "0.4.0 (unknown)"}, {"version": "0.3.0"}, {"ids": [1]},
                    {"ids": [11155111]}, {"ids": [31337]}, {"content_scripts": []}, {"extra": ["content.js"]},
                    {"extra": ["inpage.js"]}, {"extra": ["assets/core.wasm"]}, {"extra": ["assets/device-worker.js"]}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.validate(**bad)

    def test_build_ignores_local_flags_and_secrets(self):
        with patch.dict("os.environ", {"MAINNETS_ON": "1", "RELAYER_REPO_KEY": "test", "VITE_FLAT_WALLET": "1"}), \
                patch("store_release.subprocess.run") as run:
            release.build(self.root)
        for call in run.call_args_list:
            env = call.kwargs["env"]
            self.assertNotIn("MAINNETS_ON", env)
            self.assertNotIn("RELAYER_REPO_KEY", env)
            self.assertNotIn("VITE_FLAT_WALLET", env)

    def test_versions_including_lockfile(self):
        (self.root / "extension").mkdir()
        for filename in ("package.json", "extension/manifest.json"):
            (self.root / filename).write_text(json.dumps(self.manifest))
        lock = self.root / "package-lock.json"
        lock.write_text(json.dumps({"version": "0.4.0", "packages": {"": {"version": "0.3.0"}}}))
        with self.assertRaisesRegex(ValueError, "versions differ"):
            release.version_of(self.root)

    def test_refuse_stale_destination(self):
        with self.assertRaisesRegex(ValueError, "exists"):
            release.prepare(self.root, None)

    def test_repository_has_release_notes_and_synchronized_versions(self):
        app = release.ROOT / "app"
        version = release.version_of(app)
        self.assertTrue((app / "extension/store/notes" / f"{version}.md").read_text().strip())
