"""Check the admin certificate CLI with a fake keytool and disposable inputs."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class AdminCertificate(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.script = self.root / "check-admin-certificate.sh"
        shutil.copy(Path(__file__).resolve().parents[1] / self.script.name, self.script)
        self.store = self.root / "test store.p12"
        self.store.touch()
        self.password = self.root / "password file"
        self.password.write_text("test-only-canary-7293\n")
        self.password.chmod(0o600)
        (self.root / "release").mkdir()
        tool = self.root / "bin/keytool"
        tool.parent.mkdir()
        tool.write_text("""#!/usr/bin/env python3
from pathlib import Path
import sys
args = sys.argv[1:]
Path("called").touch()
assert sys.stdin.read() == ""
assert args.count("-storepass:file") == 1 and "-storepass" not in args
assert args[args.index("-storepass:file") + 1] == str(Path("password file").resolve())
assert args[args.index("-keystore") + 1] == str(Path("test store.p12").resolve())
assert args[args.index("-alias") + 1] == "winterlock-admin"
assert not any(Path("password file").read_text().strip() in arg for arg in args)
Path(args[args.index("-file") + 1]).write_bytes(b"mock certificate")
""")
        tool.chmod(0o700)

    def check_cli(self, cert=b"mock certificate", *, prompt=False):
        pin = hashlib.sha256(cert).hexdigest()
        policy = {"variants": {"admin": {"certificateSha256": pin}}}
        (self.root / "release/policy.json").write_text(json.dumps(policy))
        cmd = [self.script, self.store]
        if not prompt:
            cmd.extend(["--password-file", self.password])
        result = subprocess.run(cmd, cwd=self.root, input="unused pipe data",
                                env={"JAVA_HOME": str(self.root), "PATH": "/usr/bin:/bin"},
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=10)
        self.assertNotIn("test-only-canary-7293", result.stdout)
        return result

    def test_match(self):
        result = self.check_cli()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertTrue((self.root / "called").exists())
        self.assertIn("MATCH.", result.stdout)

    def test_mismatch(self):
        result = self.check_cli(b"different certificate")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("MISMATCH.", result.stdout)

    def test_missing_password_file(self):
        self.password.unlink()
        self.assertEqual(self.check_cli().returncode, 2)
        self.assertFalse((self.root / "called").exists())

    def test_missing_keystore(self):
        self.store.unlink()
        self.assertEqual(self.check_cli().returncode, 2)
        self.assertFalse((self.root / "called").exists())

    def test_no_terminal_without_password_file(self):
        self.assertEqual(self.check_cli(prompt=True).returncode, 2)
        self.assertFalse((self.root / "called").exists())
