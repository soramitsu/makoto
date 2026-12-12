"""PE loader controls for the Windows fixtures."""

from pathlib import Path
import shutil
import struct
import tempfile
import unittest

import refine
import symbolic
from pe import parse


TARGETS = [("x86_64", 0x8664), ("aarch64", 0xAA64)]
INPUT = (b"ReadFile", b"GetLastError")
WORKSPACE = (b"HeapAlloc", b"HeapFree", b"GetProcessHeap")
IMPORTS = [(), INPUT, WORKSPACE, INPUT + WORKSPACE]
BASE = 0x140000000
OPT = 88
SECTIONS = OPT + 240
RO = 1024
# Offsets in .rdata. Both tables have room for eight APIs and a null thunk.
LOOKUP = 0x38
IAT = LOOKUP + 9 * 8
DLL = IAT + 9 * 8
NAMES = DLL + 16
RO_SIZE = NAMES + 8 * 24
RELOC = 2048


def fixture(machine=0x8664, extra=()):
    image = bytearray(2560)
    names = (b"ExitProcess", b"GetStdHandle", b"WriteFile", *extra)
    input_stream = b"ReadFile" in extra

    def write(offset, fmt, *values):
        struct.pack_into("<" + fmt, image, offset, *values)

    write(0, "2s58xI", b"MZ", 64)
    write(64, "4sHH12xHH", b"PE", machine, 4, 240, 0x22)
    write(OPT, "H14xI4xQII", 0x20B, 0x1000, BASE, 4096, 512)
    write(OPT + 56, "II4xHH36xI", 20480, 512, 3, 0x8160, 16)
    for i, rva, size in [(1, 0x2010, 40), (5, 0x4000, 12), (12, 0x2000 + IAT, 8 * (len(names) + 1))]:
        write(OPT + 112 + 8 * i, "II", rva, size)
    for i, (label, size, flags) in enumerate([
        (b".text", 4, 0x60000020), (b".rdata", RO_SIZE, 0x40000040),
        (b".data", 16 if input_stream else 8, 0xC0000040), (b".reloc", 12, 0x42000040),
    ]):
        write(SECTIONS + 40 * i, "8sIIII12xI", label, size, 4096 * (i + 1), 512, 512 * (i + 1), flags)
    # Only the first RET is in the virtual .text section. The second is raw padding.
    ret = 0xD65F03C0 if machine == 0xAA64 else 0xC3
    write(512, "II", ret, ret)
    write(RO, "QQI8xII", BASE + 0x3000, BASE + 0x3008 if input_stream else 0,
          0x2000 + LOOKUP, 0x2000 + DLL, 0x2000 + IAT)
    write(RO + DLL, "16s", b"KERNEL32.dll")
    for index, name in enumerate(names):
        offset = NAMES + index * 24
        write(RO + offset, "2x22s", name)
        for table in (LOOKUP, IAT):
            write(RO + table + index * 8, "Q", 0x2000 + offset)
    write(RELOC, "IIHH", 0x2000, 12, 0xA000, 0xA008 if input_stream else 0)
    return bytes(image)


def malformed(machine):
    for extra in [(b"ReadFile",), (b"HeapAlloc", b"HeapFree"), (b"ReadFile", b"HeapAlloc"),
                  (b"ReadFile", b"ReadFile"), INPUT + (b"WriteFile",), INPUT + WORKSPACE[:-1],
                  INPUT + (b"HeapAlloc", b"HeapFree", b"OtherHeap")]:
        yield "imports_" + b"_".join(extra).decode(), fixture(machine, extra)
    image = fixture(machine)
    for end in (63, OPT, SECTIONS + 159, RO, RELOC, len(image) - 1):
        yield f"truncated_{end}", image[:end]
    yield "wrong_machine", fixture(0xAA64 if machine == 0x8664 else 0x8664)
    for offset, fmt, value in [
        (OPT + 16, "I", 0x1004),                 # entry in alignment padding
        (OPT + 24, "Q", BASE + 65536),           # wrong preferred image base
        (OPT + 112 + 9 * 8, "I", 0x2000),       # TLS directory
        (SECTIONS + 36, "I", 0xE0000020),       # writable code
        (SECTIONS + 40 + 12, "I", 0x1000),      # overlapping sections
        (RO + IAT, "Q", 0x2000 + NAMES + 24),    # mismatched thunk
        (RO + DLL, "B", 88),                     # wrong DLL
        (RO + NAMES + 2, "B", 88),               # wrong import
        (RO, "Q", BASE + 0x3008),               # target in padding
        (RELOC, "I", 0x1000),                   # executable relocation
        (RELOC + 4, "I", 16),                   # truncated block
        (RELOC + 8, "H", 0x3000),               # unsupported HIGHLOW
        (RELOC + 8, "H", 0xA000 + IAT),          # IAT collision
        (RELOC + 10, "H", 0xA000),              # duplicate DIR64
    ]:
        changed = bytearray(image)
        struct.pack_into("<" + fmt, changed, offset, value)
        yield f"field_{offset}_{value}", bytes(changed)


def lean_controls():
    # Compare the loaded sections and every IAT and DIR64 slot on valid files.
    def pointer(slot, value):
        target = f".image {value}" if isinstance(value, int) else f".api .{value[0].lower()}{value[1:]}"
        return f"({slot}, {target})"

    code = "import PE\n" + refine.PRELUDE
    for arch, machine in TARGETS:
        arm = arch == "aarch64"
        for extra in IMPORTS:
            name = f"{arch}_imports_{len(extra)}"
            image = fixture(machine, extra)
            loaded = parse(image, arch)
            sections = ", ".join(f"({va}, {len(data)}, 0x{data[::-1].hex()})" for va, data in loaded.data)
            slots = ", ".join(pointer(k, v) for k, v in loaded.pointers.items())
            code += refine.program(arch, image, name)
            code += f"""
theorem loads_{name} : ({name}.any fun p =>
    p.arm == {str(arm).lower()} && p.entry == {loaded.entry} && p.base == {loaded.code[0]} &&
    (p.code p.entry).map Insn.next == some (p.entry + {4 if arm else 1}) &&
    (p.code (p.entry + 4)).isNone &&
    p.sections == [{sections}] && p.pointers == [{slots}]) = true := by decide +kernel
"""
        for label, image in malformed(machine):
            name = f"{arch}_{label}"
            code += refine.program(arch, image, name)
            code += f"theorem rejects_{name} : {name}.isNone = true := by decide +kernel\n"
    return code


class PETests(unittest.TestCase):
    def test_initialized_bytes_and_loader_slots(self):
        for arch, machine in TARGETS:
            image = fixture(machine)
            loaded = parse(image, arch)
            self.assertEqual(loaded.entry, BASE + 0x1000)
            self.assertEqual(loaded.code, (loaded.entry, image[512:516]))
            self.assertEqual(loaded.data[0], (BASE + 0x2000, image[RO:RO + RO_SIZE]))
            self.assertEqual(loaded.pointers, {
                BASE + 0x2000: BASE + 0x3000, BASE + 0x2080: "ExitProcess",
                BASE + 0x2088: "GetStdHandle", BASE + 0x2090: "WriteFile",
            })

    def test_complete_input_and_workspace_imports(self):
        for arch, machine in TARGETS:
            for extra in IMPORTS[1:]:
                loaded = parse(fixture(machine, extra), arch)
                for index, name in enumerate(extra):
                    self.assertEqual(loaded.pointers[BASE + 0x2098 + index * 8], name.decode())
                if b"ReadFile" in extra:
                    self.assertEqual(loaded.pointers[BASE + 0x2008], BASE + 0x3008)

    def test_reject_malformed_layout_and_loader_writes(self):
        for arch, machine in TARGETS:
            for label, image in malformed(machine):
                with self.subTest(arch=arch, mutation=label), self.assertRaises(ValueError):
                    parse(image, arch)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "Lean toolchain unavailable")
    def test_lean_loader(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            refine.prepare_toolchain(directory)
            for module in refine.MODEL:
                source = (refine.HERE / f"{module}.lean").read_text(encoding="utf-8")
                refine.compile_module(directory, module, source)
                if module == "PE":
                    break
            refine.compile_module(directory, "PEControls", lean_controls())
            for arch, machine in TARGETS:
                with self.subTest(arch=arch):
                    binary = fixture(machine, INPUT + WORKSPACE)
                    image = parse(binary, arch)
                    source = ("import Lean\nimport PE\n" + refine.PRELUDE
                              + refine.program(arch, binary))
                    # Replace the fixture's RET with an unsupported instruction.
                    # Prove disagreement at the entry, avoiding a comparison of
                    # the entire instruction fetch functions on open arguments.
                    trap = bytes(4) if arch == "aarch64" else b"\xcc"
                    changed = binary[:512] + trap + binary[512 + len(trap):]
                    control = refine.program(arch, changed, "edited") + """
def decodesEntry (file : Option Image) : Bool :=
  file.any fun p => (p.code p.entry).isSome

theorem changed_code : edited ≠ some parsed := by
  have h : decodesEntry edited ≠ decodesEntry (some parsed) := by decide +kernel
  exact fun eq => h (congrArg decodesEntry eq)
"""
                    refine.compile_module(directory, "Loaded", source + symbolic.parsed(arch, image) + control)
                    # Move only the proposed entry. The raw file is unchanged.
                    image.entry += 4
                    with self.assertRaisesRegex(ValueError, "declaration type mismatch, 'parsed_eq'"):
                        refine.compile_module(directory, "Moved", source + symbolic.parsed(arch, image))


if __name__ == "__main__":
    unittest.main()
