"""Portable controls for the Windows provider builder. No downloads needed."""

import hashlib
import json
import os
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch

import build


def member(name, data, date):
    header = f"{name:<16}{date:<12}{'':<12}{0:<8}{len(data):<10}".encode()
    return header + bytes([96, 10]) + data + b"\n" * (len(data) % 2)


def archive(machine=0x8664, date=1234):
    obj = struct.pack("<HHIIIHH", machine, 0, date, 0, 0, 0, 0) + b"body"
    return (b"!<arch>\n" + member("/", b"index", date) + member("//", b"long.obj\0", date)
            + member("/0", obj, date))


class ProviderTests(unittest.TestCase):
    def test_visual_studio_discovery_with_side_by_side_tools(self):
        for arch, (target, *_) in build.TARGETS.items():
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "Microsoft Visual Studio/18/Enterprise"
                sdk = Path(tmp) / "Windows Kits/10/Lib"
                assembler = "armasm64.exe" if target == "arm64" else "ml64.exe"
                for toolset in ("14.44.35207", "14.50.35717"):
                    vc = root / "VC/Tools/MSVC" / toolset
                    tools = vc / "bin" / ("Host" + target) / target
                    tools.mkdir(parents=True)
                    for exe in ("cl.exe", "lib.exe", assembler):
                        (tools / exe).touch()
                    crt = vc / "lib" / target
                    crt.mkdir(parents=True)
                    (crt / "libcmt.lib").touch()
                for kit in ("10.0.26100.0", "10.0.28000.0"):
                    for part, name in (("ucrt", "libucrt.lib"), ("um", "kernel32.lib")):
                        lib = sdk / kit / part / target
                        lib.mkdir(parents=True)
                        (lib / name).touch()
                with patch.dict(os.environ, {"ProgramFiles(x86)": tmp, "SystemRoot": tmp}), \
                        patch.object(build.platform, "machine", return_value=target), \
                        patch.object(build.subprocess, "check_output", return_value=str(root)) as query:
                    env = build.msvc_environment(arch)
                    self.assertIn("[17.0,19.0)", query.call_args.args[0])
                    self.assertIn("14.44.35207", env["PATH"])
                    self.assertIn("10.0.26100.0", env["LIB"])
                    self.assertEqual(env["VSCMD_ARG_TGT_ARCH"], target)
                    # Skip incomplete installations even when preferred.
                    preferred = Path(env["PATH"].split(os.pathsep)[0])
                    (preferred / assembler).unlink()
                    self.assertIn("14.50.35717", build.msvc_environment(arch)["PATH"])
                    (tools / assembler).unlink()
                    with self.assertRaisesRegex(RuntimeError, target):
                        build.msvc_environment(arch)

    def test_both_archive_and_coff_timestamps_are_removed(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "openssl.lib"
            for _, machine, _, _ in build.TARGETS.values():
                path.write_bytes(archive(machine))
                self.assertEqual(build.reproducible_archive(path, machine), archive(machine, date=0))

    def test_wrong_architecture_import_objects_and_truncation_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "blst.lib"
            for data in (archive(0xAA64), archive(0), archive()[:-1], b"!<arch>\n", b"bad"):
                with self.subTest(length=len(data)), self.assertRaises(ValueError):
                    path.write_bytes(data)
                    build.reproducible_archive(path, 0x8664)

    def test_offline_cache_is_checked_on_every_use(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            pin = {"url": "https://example.invalid/source", "sha256": hashlib.sha256(b"ok").hexdigest()}
            item = cache / "source"
            with self.assertRaises(ValueError):
                build.source(pin, cache, offline=True)
            item.write_bytes(b"ok")
            self.assertEqual(build.source(pin, cache, offline=True), item)
            item.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                build.source(pin, cache, offline=True)

    def test_supplier_lock_includes_both_build_tools(self):
        lock = json.loads(build.LOCK.read_bytes())
        self.assertEqual(lock.pop("schema"), "makoto.windows-providers.v1")
        self.assertEqual(set(lock), {"openssl", "blst", "perl", "jom"})
        for item in lock.values():
            self.assertRegex(item["sha256"], "^[0-9a-f]{64}$")
            self.assertTrue(item["url"].startswith("https://"))
            self.assertTrue(item["checksum_source"].startswith("https://"))

    def test_build_directory_rejects_concurrent_use(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(build, "WORK", Path(tmp)):
            with build.build_directory("x86_64") as work:
                marker = work / "marker"
                marker.write_text("running")
                with self.assertRaises(FileExistsError), build.build_directory("x86_64"):
                    pass
                self.assertEqual(marker.read_text(), "running")
            self.assertFalse(work.exists())


if __name__ == "__main__":
    unittest.main()
