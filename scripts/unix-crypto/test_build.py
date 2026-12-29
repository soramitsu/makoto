"""Controls for the provider builder. They need no source archive, compiler or network."""

import io
import json
from pathlib import Path, PurePosixPath
import struct
import tempfile
import unittest
from unittest.mock import patch

import build

MAC, ARM, X86 = "arm64-apple-macos", "aarch64-unknown-linux-musl", "x86_64-unknown-linux-musl"


def member(name, data, date=b"1766666666", owner=b"501"):
    header = name.ljust(16) + date.ljust(12) + owner.ljust(6) + b"20".ljust(6) + b"100600".ljust(8)
    return header + str(len(data)).encode().ljust(10) + b"`\n" + data + b"\n" * (len(data) % 2)


def elf(machine, body):
    return b"\x7fELF\x02\x01" + bytes(12) + struct.pack("<H", machine) + body


MACHO = b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01"


class ProviderTests(unittest.TestCase):
    def test_an_archive_keeps_its_contents_and_loses_its_origin(self):
        linux = lambda **origin: (b"!<arch>\n" + member(b"/", b"index", **origin) + member(b"//", b"long.o/\n", b"", b"")
                                  + member(b"/0", elf(62, b"code!"), **origin))
        one = build.reproducible_archive(linux(), X86)
        self.assertEqual(one, build.reproducible_archive(linux(date=b"1", owner=b"0"), X86))
        self.assertEqual(len(one), len(linux()))
        self.assertIn(elf(62, b"code!"), one)
        self.assertNotIn(b"501", one)
        mac = (b"!<arch>\n" + member(b"#1/20", b"__.SYMDEF SORTED".ljust(20, b"\0") + b"toc!")
               + member(b"#1/12", b"x25519.o".ljust(12, b"\0") + MACHO + b"code"))
        self.assertIn(MACHO + b"code", build.reproducible_archive(mac, MAC))
        for bad, target in ((linux(), ARM), (linux(), MAC), (mac, X86), (b"!<arch>\n", X86), (linux()[:-3], X86),
                            (b"!<thin>\n" + linux()[8:], X86)):
            with self.assertRaises(ValueError):
                build.reproducible_archive(bad, target)

    def test_only_the_pinned_source_is_built(self):
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / f"openssl-{build.pin()['version']}.tar.gz"
            archive.write_bytes(b"another source")
            with self.assertRaisesRegex(ValueError, "the pinned OpenSSL source has"):
                build.source(archive)

    def test_nothing_is_downloaded(self):
        arguments = ["build.py"]
        with patch("sys.argv", arguments), patch.dict("os.environ", clear=True), \
                patch("platform.system", return_value="Linux"), patch("platform.machine", return_value="x86_64"), \
                patch("sys.stderr", io.StringIO()) as errors, self.assertRaises(SystemExit):
            build.main()
        self.assertIn("nothing is downloaded", errors.getvalue())
        self.assertNotRegex(Path(build.__file__).read_text(), r"urllib|curl|http|socket")

    def test_two_different_builds_are_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            one, two = Path(tmp) / "one", Path(tmp) / "two"
            for prefix in (one, two):
                (prefix / "lib").mkdir(parents=True)
                (prefix / "lib/libssl.a").write_bytes(b"same")
            build.compare(one, two)
            (two / "lib/extra").write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "differ in lib/extra"):
                build.compare(one, two)
            (one / "lib/extra").write_bytes(b"x")
            with self.assertRaisesRegex(ValueError, "differ in lib/extra"):
                build.compare(one, two)

    def test_the_options_of_a_target(self):
        for target in build.HOSTS.values():
            places = {} if target == MAC else {
                "{clang}": PurePosixPath("/c/include"), "{musl}": PurePosixPath("/m")
            }
            name, *arguments = build.configuration(target, places)
            self.assertEqual(name.split("-")[0], "darwin64" if target == MAC else "linux")
            self.assertIn("no-shared", arguments)
            self.assertNotIn("no-asm", arguments)
            self.assertEqual("-isystem/m" in arguments, target != MAC)
            self.assertFalse([a for a in arguments if " " in a or "{" in a])
        with self.assertRaises(ValueError):
            build.configuration(X86, {})

    def test_the_lock_names_every_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            prefix = Path(tmp)
            (prefix / "include/openssl").mkdir(parents=True)
            (prefix / "lib").mkdir()
            names = ("include/openssl/evp.h", "include/openssl/ssl.h", "lib/libcrypto.a", "lib/libssl.a")
            for name in names:
                (prefix / name).write_bytes(name.encode())
            record = json.loads(build.inventory(X86, prefix))
            self.assertEqual(sorted(record["files"]), sorted(names))
            self.assertEqual(record["files"]["lib/libssl.a"], build.tool(b"lib/libssl.a"))
            self.assertEqual((record["target"], record["sources"]["openssl"]), (X86, build.pin()))
            self.assertNotEqual(build.inventory(X86, prefix), build.inventory(ARM, prefix))


if __name__ == "__main__":
    unittest.main()
