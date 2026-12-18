"""Kernel replay and negative controls for the two Win64 scalar checks."""

import json
from pathlib import Path
import shutil
import struct
import tempfile
import unittest

import bls_scalar
import refine


def scalar(value):
    limbs = [(value >> (64 * i)) % 2**64 for i in range(4)]
    return "⟨" + ", ".join(map(str, limbs)) + "⟩"


def caller(arch):
    # The function is at 0x1000, this caller at 0x1080 and the order at 0x2010.
    if arch == "x86_64":
        return b"\x48\x8d\x15" + struct.pack("<iBi", 0x2010 - 0x1087, 0xE9, -140)
    return struct.pack("<III", 0xB0000008, 0x91004101, 0x17FFFFDE)


class ScalarTests(unittest.TestCase):
    def test_scalar_code_references(self):
        for arch, body in bls_scalar.CODE.items():
            with self.subTest(arch=arch):
                code = body.ljust(128, b"\0") + caller(arch)
                constants = bytes(16) + bls_scalar.ORDER.to_bytes(32, "little")

                def check(text, data=constants):
                    return bls_scalar.check_predicate(arch, 0x1000, text, 0x2000, data)

                self.assertEqual(check(code), (0x1000, 0x2010))
                for changed in (bytes(1) + code[1:], code + body, code[:-4] + bytes(4)):
                    with self.assertRaises(ValueError):
                        check(changed)
                for data in (constants[:-1] + bytes(1), bytes(1) + constants):
                    with self.assertRaisesRegex(ValueError, "order"):
                        check(code, data)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_arithmetic(self):
        source = refine.module_path("BlsScalar").read_text(encoding="utf-8")
        order = bls_scalar.ORDER
        vectors = Path(__file__).resolve().parents[3] / "scripts/windows-crypto/vectors.json"
        scalars = [int.from_bytes(bytes.fromhex(row["scalar"]), "little")
                   for row in json.loads(vectors.read_bytes())["bls"]]
        self.assertIn(order - 1, scalars)
        source += "\nopen Windows.BlsScalar\n"
        for value in [0, 1, order, order + 1, 2**256 - 1] + scalars:
            for function in ("x64", "arm64"):
                expected = int(0 < value < order)
                source += f"#guard {function} {scalar(value)} {scalar(order)} == {expected}\n"
        names = ("opposite", "same", "nonzero", "borrow", "x64_correct", "arm64_correct")
        source += "".join(f"#print axioms Windows.BlsScalar.{name}\n" for name in names)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            refine.prepare_toolchain(directory)
            log = refine.compile_module(directory, "BlsScalar", source)
        self.assertEqual(log, [refine.axioms(f"Windows.BlsScalar.{name}") for name in names])
