from pathlib import Path
import unittest
from unittest.mock import patch

from inspect_apk import inspect

ADMIN = "eth.winterlock.admin"
BADGING = f"""package: name='{ADMIN}' versionCode='3' versionName='0.3.0'
uses-permission: name='android.permission.CAMERA'
uses-permission: name='{ADMIN}.DYNAMIC_RECEIVER_NOT_EXPORTED_PERMISSION'
"""


class Package(unittest.TestCase):
    def check(self, data, variant="admin", code=3):
        with patch.dict("os.environ", {"ANDROID_HOME": "/sdk"}), \
                patch("inspect_apk.subprocess.check_output", return_value=data):
            inspect(Path("fixture.apk"), variant, "0.3.0", code)

    def test_accepts_expected(self):
        self.check(BADGING)

    def test_wrong_package(self):
        with self.assertRaisesRegex(SystemExit, "application ID"):
            self.check(BADGING, "testnet")

    def test_wrong_version(self):
        with self.assertRaisesRegex(SystemExit, "version"):
            self.check(BADGING, code=4)

    def test_debuggable(self):
        with self.assertRaisesRegex(SystemExit, "debug flag"):
            self.check(BADGING + "application-debuggable\n")

    def test_network_requested(self):
        for suffix in ("", "-sdk-23"):
            with self.assertRaisesRegex(SystemExit, "permissions"):
                self.check(BADGING + f"uses-permission{suffix}: name='android.permission.INTERNET'\n")
