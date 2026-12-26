"""Check the scheduler machine proofs and exercise both COFF readers on any host."""

from pathlib import Path
import shutil
import struct
import tempfile
import unittest

import refine
import scheduler_machine as machine


def fixture(arch):
    arm = arch == "aarch64"
    code = machine.code_section(arch)
    obj = bytearray(20 + 2*40)
    start = len(obj)
    obj.extend(code)
    rel = len(obj)
    names = ["workers", "mk_rt_yield", "__imp_ReleaseSemaphore", "__imp_Sleep",
             "__imp_WaitForSingleObject", "exit"]
    if arm:
        names.append("_MergedGlobals")
    refs = machine.relocations(arm)
    for pos, tag, name in refs:
        obj.extend(struct.pack("<IIH", pos, names.index(name), tag))
    table = len(obj)
    struct.pack_into("<HH4xII", obj, 0, machine.MACHINES[arch], 2, table, len(names))
    struct.pack_into("<8s8xIII4xH2xI", obj, 20, b".text", len(code), start, rel, len(refs),
                     0x60301020 if arm else 0x60501020)
    struct.pack_into("<8s8xI16xI", obj, 60, b".bss", 184 if arm else 8,
                     0xc0501080 if arm else 0xc0401080)
    strings = bytearray(4)
    for name in names:
        section = 2 if name in ("workers", "_MergedGlobals") else int(name == "mk_rt_yield")
        value = 72 if arm and name == "workers" else 0
        obj.extend(struct.pack("<4xIIHHBB", len(strings), value, section,
                               32 if section == 1 else 0, 3 if section == 2 else 2, 0))
        strings.extend(name.encode("ascii") + b"\0")
    struct.pack_into("<I", strings, 0, len(strings))
    return bytes(obj + strings), table


class MachineTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_permits(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            refine.prepare_toolchain(root)
            for name in ("Windows", "Arm64", "X86", "Raw", "Scheduler"):
                source = refine.module_path(name).read_text(encoding="utf-8")
                self.assertEqual(refine.compile_module(root, name, source), [], name)
            source = refine.module_path("SchedulerMachine").read_text(encoding="utf-8")
            source += "\nopen Windows.SchedulerMachine\n"
            for arch in machine.MACHINES:
                arm = str(arch == "aarch64").lower()
                code = machine.code_section(arch)
                source += f"example : codeSection {arm} = ({len(code)}, 0x{code[::-1].hex()}) := rfl\n"
            names = ["Windows.SchedulerMachine." + name for name in ("checked", "permits", "interleaved")]
            source += "".join(f"#print axioms {name}\n" for name in names)
            self.assertEqual(refine.compile_module(root, "SchedulerMachine", source),
                             [f"'{name}' depends on axioms: [propext, Quot.sound]" for name in names])

    def test_object(self):
        for arch, count in (("x86_64", 102), ("aarch64", 134)):
            data, table = fixture(arch)
            self.assertEqual(machine.mutations(arch, data), count)
            # Reject a changed worker offset, wrong section, changed function
            # storage class, writable code and a substituted external symbol.
            for pos in (table+8, table+12, table+18+16, 59, data.index(b"ReleaseSemaphore")):
                changed = bytearray(data)
                changed[pos] ^= 1
                with self.subTest(arch=arch, offset=pos), self.assertRaises(ValueError):
                    machine.check_object(arch, bytes(changed))
