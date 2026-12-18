"""Replay the ChaCha20 proof and compare the real host length checks with Lean."""

import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import chacha
import refine


def matrix(raw):
    words = struct.unpack("<16I", raw)
    rows = [", ".join(map(str, words[i:i + 4])) for i in range(0, 16, 4)]
    return "⟨" + ", ".join(f"⟨{row}⟩" for row in rows) + "⟩"


def blocks():
    rows = json.loads((chacha.TOOLS / "vectors.json").read_bytes())["chacha"]
    if len(rows) != 12:
        raise ValueError("unexpected ChaCha20 vector count")
    for row in rows:
        key, nonce, expected = (bytes.fromhex(row[k]) for k in ("key", "nonce", "blocks"))
        for i in (0, 1):
            initial = b"expand 32-byte k" + key + struct.pack("<I", i) + nonce
            yield initial, expected[i * 64:(i + 1) * 64]


def boundaries():
    maximum = 2**31 - 1
    for encrypt in (0, 1):
        for size in (0, 1, 15, 16, 17, maximum - 16, maximum - 15, 2**64 - 1):
            needed = max(0, size + (16 if encrypt else -16))
            base = [encrypt, 32, 12, 16, 16, size, size, min(needed, 2**64 - 1)]
            yield tuple(base)
            for i in range(1, len(base)):
                for diff in (-1, 1):
                    if 0 <= base[i] + diff < 2**64:
                        row = base.copy()
                        row[i] += diff
                        yield tuple(row)
        for aad in (maximum, maximum + 1, 2**64 - 1):
            yield encrypt, 32, 12, aad, aad, 32, 32, 48


def compiled_windows(directory):
    cases = list(boundaries())
    calls = [f'printf("%lld\\n", (long long)checked({",".join(f"{n}ULL" for n in row)}));'
             for row in cases]
    code = """
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
static int64_t checked(int seal, uint64_t keylen, uint64_t noncelen, uint64_t aadcap,
                       uint64_t aadlen, uint64_t datacap, uint64_t used, uint64_t cap) {
""" + chacha.guard() + """
    return (int64_t)need;
}
int main(void) {
""" + "\n".join(calls) + "\nreturn 0;\n}\n"
    tool = directory / "windows"
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Werror", "-x", "c", "-", "-o", tool],
                   input=code.encode(), check=True)
    results = subprocess.check_output([tool]).splitlines()
    for (encrypt, *sizes), n in zip(cases, results, strict=True):
        length = int(n)
        if length < 0 and length != -22:
            raise ValueError("unexpected ChaCha20 refusal")
        args = str(bool(encrypt)).lower() + " " + " ".join(map(str, sizes))
        yield f"#guard decide (admitted {args}) == {str(length >= 0).lower()}\n"
        if length >= 0:
            expected = sizes[-2] + (16 if encrypt else -16)
            if length != expected:
                raise ValueError("unexpected ChaCha20 success length")


class ChaChaTests(unittest.TestCase):
    def test_changed_host_limit(self):
        self.assertIn("INT_MAX - 16", chacha.guard())
        source = (chacha.SRC / "host_crypto.c").read_text(encoding="utf-8")
        with patch.object(Path, "read_text", return_value=source.replace("INT_MAX - 16", "INT_MAX")):
            with self.assertRaisesRegex(ValueError, "host_crypto.c"):
                chacha.guard()

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_block_and_windows(self):
        source = refine.module_path("ChaCha").read_text(encoding="utf-8")
        source += "\nopen Windows.ChaCha\n"
        for before, after in blocks():
            source += f"#guard Spec.block {matrix(before)} == {matrix(after)}\n"
        source += ("local instance (e : Bool) (k n a l d u c : Nat) : "
                   "Decidable (admitted e k n a l d u c) := by unfold admitted; infer_instance\n")
        names = ("add_correct", "quarter_correct", "schedule_correct", "rounds_correct",
                 "block_correct", "byte_correct", "windows")
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            refine.prepare_toolchain(directory)
            source += "".join(compiled_windows(directory))
            source += "".join(f"#print axioms Windows.ChaCha.{name}\n" for name in names)
            log = refine.compile_module(directory, "ChaCha", source)
        self.assertEqual(log, [
            f"'Windows.ChaCha.{name}' depends on axioms: " +
            ("[propext]" if name in ("add_correct", "byte_correct") else
             "[propext, Classical.choice, Quot.sound]" if name == "windows" else
             "[propext, Quot.sound]")
            for name in names
        ])
