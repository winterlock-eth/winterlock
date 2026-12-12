"""Small offline regression tests for comparing two independently built APKs."""
import io
import json
from pathlib import Path
import tempfile
import unittest
import zipfile
from contextlib import redirect_stdout

from build import sha
from compare import compare


class Comparison(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.a, self.b = (Path(tmp.name) / x for x in ("a", "b"))
        self.write(self.a)

    def write(self, path, body=b"payload", minute=0, binding="same"):
        path.mkdir()
        apk = path / "unsigned.apk"
        with zipfile.ZipFile(apk, "w") as z:
            z.writestr(zipfile.ZipInfo("classes.dex", (2000, 1, 1, 0, minute, 0)), body)
        (path / "build.json").write_text(json.dumps({
            "variant": "admin", "commit": "abc", "sha256": sha(apk.read_bytes()),
            "bindings": {"signer.kt": binding},
        }))

    def test_equal(self):
        self.write(self.b)
        with redirect_stdout(io.StringIO()):
            compare(self.a, self.b)

    def test_changed_member(self):
        self.write(self.b, body=b"different")
        with self.assertRaisesRegex(SystemExit, "APK/classes.dex"):
            compare(self.a, self.b)

    def test_zip_metadata(self):
        self.write(self.b, minute=1)
        with self.assertRaisesRegex(SystemExit, "ZIP structure"):
            compare(self.a, self.b)

    def test_changed_binding(self):
        self.write(self.b, binding="different")
        with self.assertRaisesRegex(SystemExit, "bindings/signer.kt"):
            compare(self.a, self.b)

    def test_tampered_output(self):
        self.write(self.b)
        (self.b / "unsigned.apk").write_bytes(b"edited")
        with self.assertRaisesRegex(SystemExit, "actual SHA-256"):
            compare(self.a, self.b)
