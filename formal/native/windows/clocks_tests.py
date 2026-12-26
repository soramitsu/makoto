"""Exercise both COFF layouts without requiring a native Windows host."""

from pathlib import Path
import shutil
import struct
import tempfile
import unittest

import clocks
import refine


def fixture(arm):
    """Construct the three COMDATs and the two independent import symbols."""
    arch = "aarch64" if arm else "x86_64"
    sections = clocks.sections(arch)
    names = [*sections, "__imp_GetTickCount64", "__imp_GetSystemTimeAsFileTime"]
    body = bytearray(20 + 40 * 3)
    for i, (name, code) in enumerate(sections.items()):
        start = len(body)
        body.extend(code)
        rel = len(body)
        symbol = 3 if i == 0 else 4
        if arm:
            body.extend(struct.pack("<IIHIIH", 4, symbol, 4, 8 if i == 0 else 12, symbol, 7))
        else:
            body.extend(struct.pack("<IIH", 6 if i == 0 else 11, symbol, 4))
        struct.pack_into("<8s8xIII4xH2xI", body, 20 + i * 40, b".text", len(code), start, rel,
                         2 if arm else 1, 0x60301020 if arm else 0x60501020)
    struct.pack_into("<HH4xII", body, 0, clocks.MACHINES[arch], 3, len(body), len(names))
    strings = bytearray(4)
    for i, name in enumerate(names):
        body.extend(struct.pack("<4xI4xHHBB", len(strings), i + 1 if i < 3 else 0, 32 if i < 3 else 0, 2, 0))
        strings.extend(name.encode() + b"\0")
    struct.pack_into("<I", strings, 0, len(strings))
    return arch, bytes(body + strings)


class ClockTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_clock_instructions(self):
        names = ["Windows.ClockMachine." + key for key in clocks.CLOCKS]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            refine.prepare_toolchain(root)
            for module in (*refine.MODEL, "Packed", "FieldRules", "Symbolic", "ClockContracts"):
                source = refine.module_path(module).read_text(encoding="utf-8")
                self.assertEqual(refine.compile_module(root, module, source), [], module)
            source = refine.module_path("ClockMachine").read_text(encoding="utf-8")
            # Check the exact byte strings consumed by the COFF reader against
            # the definition used by the instruction executor.
            source += "\nopen Windows.ClockMachine\n"
            for arch, arm in (("x86_64", "false"), ("aarch64", "true")):
                sections = clocks.sections(arch)
                for key, name in clocks.CLOCKS.items():
                    code = sections[name]
                    source += (f"example : codeSection {arm} .{key} = "
                               f"({len(code)}, 0x{code[::-1].hex()}) := rfl\n")
            source += "".join(f"\n#print axioms {name}\n" for name in names)
            self.assertEqual(refine.compile_module(root, "ClockMachine", source),
                             [refine.axioms(name) for name in names])

    def test_complete_sections(self):
        for arm in (False, True):
            arch, data = fixture(arm)
            clocks.check_object(arch, data)
            for i in range(3):
                length, start, rel = struct.unpack_from("<III", data, 20 + i * 40 + 16)
                # Change code, section permissions, relocation address, symbol
                # index and type independently, including both A64 fixups.
                end = rel + (20 if arm else 10)
                edits = [*range(start, start + length), 20 + i * 40 + 39]
                edits += [fix + k for fix in range(rel, end, 10) for k in (0, 4, 8)]
                for offset in edits:
                    with self.subTest(arch=arch, offset=offset), self.assertRaises(ValueError):
                        changed = bytearray(data)
                        changed[offset] ^= 1
                        clocks.check_object(arch, bytes(changed))

    def test_wrong_import_and_context(self):
        for arm in (False, True):
            arch, data = fixture(arm)
            for bad in (data[:-1], data.replace(b"TickCount", b"TickClock"),
                        data.replace(b"mk_os_unix_ms", b"mk_os_unix_us")):
                with self.assertRaises(ValueError):
                    clocks.check_object(arch, bad)
            with self.assertRaises(ValueError):
                clocks.check_object("x86_64" if arm else "aarch64", data)
