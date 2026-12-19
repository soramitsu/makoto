"""Small data-only tests. Use image_integrity.py --mutations on the real links."""
from hashlib import sha256
import struct
import unittest

if __package__:
    from . import image_integrity as checker
else:
    import image_integrity as checker


class InputModule(unittest.TestCase):
    def setUp(self):
        self.data = b"\x01\x02" + bytes(4094) + b"\x03\x00"
        self.module = (
            b"import Std\nnamespace NiuePay.Mach\nset_option maxRecDepth 16384\n"
            b"set_option maxHeartbeats 8000000\ndef length : Nat := 4098\n"
            b"def pages (index : Nat) : Nat := if index < 2 then (if index < 1 then 0x"
            + b"00"*4094 + b"0201 else 0x0003) else 0\n"
            b"def closureWords : List Nat := [0x1020304]\n"
            b"def adapterWords : List Nat := [0x0]\n"
            b"def batchWords : List Nat := [0xffffffff]\nend NiuePay.Mach\n")
        self.code = {"closure": bytes([4, 3, 2, 1]), "adapter": bytes(4), "batch": b"\xff"*4}

    def test_short_page_and_endianness(self):
        report = checker.check_lean(self.module, self.data, self.code)
        self.assertEqual(report["literal_pages"], 2)
        self.assertEqual(report["module_sha256"], sha256(self.module).hexdigest())

    def test_no_ignored_fields(self):
        for old, new in [(b"index < 1", b"index < 2"), (b"0201", b"0102"),
                         (b"0x0003", b"0x03"), (b"else 0\n", b"else 1\n"),
                         (b"0x1020304", b"0x4030201"), (b"0x0]", b"0x00]"),
                         (b"0xffffffff", b"0x100000000"), (b"4098", b"4097"),
                         (b"end NiuePay.Mach\n", b"end NiuePay.Mach\n#eval 0\n")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                checker.check_lean(self.module.replace(old, new), self.data, self.code)


class DyldFields(unittest.TestCase):
    def test_canonical_uleb(self):
        stream = checker.Stream(b"\x00\x81\x01\x81\x80\x01")
        self.assertEqual([stream.uleb() for _ in range(3)], [0, 129, 16385])
        for data in [b"", b"\x81", b"\x80\x00", b"\x80\x81\x00", b"\x80\x80\x80\x01"]:
            with self.subTest(data=data), self.assertRaises(ValueError):
                checker.Stream(data).uleb()

    def test_export_termination(self):
        self.assertEqual(checker.exports(b"\0\1a\0\5\2\0\7\0"), {b"a": 7})
        for data in [b"\0\1a\0\0", b"\0\1a\0\6", b"\0\1a\0\5\2\1\7\0"]:
            with self.subTest(data=data), self.assertRaises(ValueError):
                checker.exports(data)


class Signature(unittest.TestCase):
    def test_slice_size_and_signed_extent(self):
        covered = bytes(441328)
        slots = sha256(bytes(4096)).digest()*107 + sha256(bytes(3056)).digest()
        blob = struct.pack(">5I", 0xfade0cc0, 3572, 1, 0, 20)
        header = struct.pack(">10I", 0xfade0c02, 3552, 0x20400, 0x20002, 96, 88, 0,
                             108, len(covered), 0x2002000c)
        directory = header + bytes(32) + struct.pack(">QQ", 238536, 1) + b"measure\0" + slots
        image = covered + blob + directory + bytes(4)

        def signature(data):
            return checker.check_signature(data, len(covered), executable_size=238536)

        self.assertEqual(signature(image)["signed_pages"], 108)
        with self.assertRaisesRegex(ValueError, "CodeDirectory layout"):
            checker.check_signature(image, len(covered))  # chain executable size
        for offset in [0, len(covered)-1, len(covered)+20+72, len(image)-5]:
            changed = bytearray(image)
            changed[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                signature(changed)

    def test_entire_code_limit_including_partial_page(self):
        covered = bytes(130*4096) + bytes(range(192))
        slots = sha256(bytes(4096)).digest()*130 + sha256(bytes(range(192))).digest()
        blob = struct.pack(">5I", 0xfade0cc0, 4308, 1, 0, 20)
        header = struct.pack(">10I", 0xfade0c02, 4288, 0x20400, 0x20002, 96, 88, 0,
                             131, len(covered), 0x2002000c)
        directory = header + bytes(32) + struct.pack(">QQ", 301344, 1) + b"measure\0" + slots
        image = covered + blob + directory + bytes(4)
        report = checker.check_signature(image, len(covered))
        self.assertEqual(report["code_directory_sha256"], sha256(directory).hexdigest())
        for offset in [0, 4095, 4096, len(covered)-1, len(covered), len(image)-5, len(image)-1]:
            changed = bytearray(image)
            changed[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                checker.check_signature(changed, len(covered))


if __name__ == "__main__":
    unittest.main()
