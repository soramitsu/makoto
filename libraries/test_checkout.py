"""Offline checks for the independent Kamotsu library checkout command."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import checkout
else:
    import checkout


class CheckoutTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.pin = {
            "url": "https://github.com/soramitsu/makoto-byteorder.git",
            "revision": "a" * 40,
            "sha256": "b" * 64,
        }

    def write_sources(self, name="byteorder"):
        fields = "".join(f'{key} = "{value}"\n' for key, value in self.pin.items())
        (self.root / "sources.toml").write_text(f'[libraries."{name}"]\n{fields}')

    def test_invalid_pins_fail_before_checkout(self):
        self.write_sources()
        self.assertEqual(checkout.load_sources(self.root), {"byteorder": self.pin})
        self.write_sources("../escape")
        with self.assertRaisesRegex(ValueError, "package name"):
            checkout.load_sources(self.root)
        for key, value in (("url", "file:///tmp"), ("revision", "main"), ("sha256", "123")):
            with self.subTest(key=key), patch.dict(self.pin, {key: value}):
                self.write_sources()
                with self.assertRaises(ValueError):
                    checkout.load_sources(self.root)

    def test_digest_binds_mode_path_bytes_and_rejects_symlinks(self):
        checkout.git(self.root, "init", "--object-format=sha1")
        src = self.root / "src"
        src.mkdir()
        (src / "a").write_bytes(b"one")
        (src / "b").write_bytes(b"two")
        checkout.git(self.root, "add", "src")
        expected = hashlib.sha256(
            b"100644 src/a\0" + hashlib.sha256(b"one").digest()
            + b"100644 src/b\0" + hashlib.sha256(b"two").digest()
        ).hexdigest()
        self.assertEqual(checkout.source_digest(self.root), expected)
        (src / "a").write_bytes(b"changed")
        self.assertNotEqual(checkout.source_digest(self.root), expected)
        src.rename(self.root / "actual")
        src.symlink_to(self.root / "actual", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "regular file"):
            checkout.source_digest(self.root)

    def test_check_only_reports_missing_and_preserves_existing_paths(self):
        self.write_sources()
        script = self.root / "checkout.py"
        script.write_bytes(Path(checkout.__file__).read_bytes())
        result = subprocess.run(
            [sys.executable, script, "--check"], capture_output=True, text=True,
            env={**os.environ, "GIT_ALLOW_PROTOCOL": "file"},
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("checkout missing", result.stdout)
        destination = self.root / "byteorder"
        self.assertFalse(destination.exists())
        destination.mkdir()
        with self.assertRaisesRegex(ValueError, "independent"):
            checkout.checkout(self.root, "byteorder", self.pin, False)
        self.assertTrue(destination.is_dir())
        destination.rmdir()
        destination.symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "independent"):
            checkout.checkout(self.root, "byteorder", self.pin, False)
        self.assertTrue(destination.is_symlink())

    def test_pinned_local_fetch_and_refusals(self):
        # Reuse an existing signed history, so this test needs no signing key.
        fixture = Path(__file__).resolve().parent / "byteorder"
        if not (fixture / ".git").exists():
            self.skipTest("populate byteorder to exercise the local Git transport")
        self.pin["revision"] = checkout.git(fixture, "rev-parse", "HEAD").decode().strip()
        self.pin["sha256"] = checkout.source_digest(fixture)
        destination = self.root / "byteorder"
        offline = {
            "GIT_ALLOW_PROTOCOL": "file",
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": f"url.{fixture.as_uri()}.insteadOf",
            "GIT_CONFIG_VALUE_0": self.pin["url"],
        }
        with patch.dict(os.environ, offline):
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                checkout.checkout(self.root, "byteorder", {**self.pin, "sha256": "0" * 64}, False)
            self.assertEqual(list(self.root.iterdir()), [])
            checkout.checkout(self.root, "byteorder", self.pin, False)
            checkout.checkout(self.root, "byteorder", self.pin, True)
            with self.assertRaisesRegex(ValueError, "package name mismatch"):
                checkout.verify(destination, "wrong", self.pin)
            for key, value in (("revision", "0" * 40), ("url", "https://github.com/other/lib")):
                with self.subTest(key=key), self.assertRaises(ValueError):
                    checkout.checkout(self.root, "byteorder", {**self.pin, key: value}, False)
            manifest = destination / "Kamotsu.toml"
            manifest.write_text("local edits")
            with self.assertRaisesRegex(ValueError, "local changes"):
                checkout.checkout(self.root, "byteorder", self.pin, False)
            self.assertEqual(manifest.read_text(), "local edits")


if __name__ == "__main__":
    unittest.main()
