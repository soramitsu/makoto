"""Private handler and generated module checks without a benchmark archive."""
from copy import copy
from dataclasses import replace
from importlib.util import find_spec
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

AVAILABLE = all(find_spec(n) is not None for n in ("unicorn", "capstone", "z3"))
if AVAILABLE:
    if __package__:
        from . import handler_binding as h
    else:
        import handler_binding as h


def fixture():
    # Little-endian words in fetch order. Leave unrelated bytes zero.
    words = """
    d10083ff a9017bfd 910043fd a90007e0 f00000a1 9102c021 f00000a6
    9108a0c6 97fffa79 910003e0 910023e2 aa0103e3 d2800004 14000691
    d10243ff a9087bfd 910203fd a90007e0 a9010fe2 90000048 9110e508
    52800049 a90227e8 b50001c4 910083e8 d0fffe69 912c4129 a90427e8
    b0fffe68 912cc108 910003e9 a90523e9 910043e9 a90623e9 d0000040
    91261400 14000012 910103e1 aa0603e2 94000001 d10103ff a9037bfd
    9100c3fd a90087e0 910023e8 a9018be8 52800028 790053e8 910063e0
    97ffeb4f d100c3ff a9027bfd 910083fd a9402009 a900a3e9 f9000fe0
    910023e0 97fffeac a9bf7bfd 910003fd 94000001 d10103ff a9024ff4
    a9037bfd 9100c3fd f9400008 f9400509 37000189 92800008 f9000fe0
    f90003e8 a940a002 39404103 39404504 b00000e1 9115c021 910003e0
    97ff82e8 d103c3ff a9096ffc a90a67fa a90b5ff8 a90c57f6 a90d4ff4
    a90e7bfd 910383fd a90087e0 f9000fe2 f00001e9 91334129 5280002a
    """
    image = bytearray(0x460a4)
    for pc, word in zip(h.PC, words.split(), strict=True):
        struct.pack_into("<I", image, pc, int(word, 16))
    struct.pack_into("<I", image, 0x214c8, 0xf82a0129)
    return bytes(image)


@unittest.skipUnless(AVAILABLE, "requires the ARM64 replay environment")
class Handoff(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = fixture()
        cls.ops, cls.entry = h.rt.handler_exit(cls.data)

    def test_complete_path_and_controls(self):
        result = h.audit(self.data, self.ops, self.entry, mutations=True)
        self.assertEqual(len(result.pop("rejected")), 6)
        self.assertEqual(result, h.EXPECTED)
        self.assertEqual((result["loads"], result["stores"], result["initialized_bytes"]),
                         (8, 53, 418))

    def test_reassigned_pc_and_changed_bytes(self):
        with self.assertRaisesRegex(ValueError, "handler pc"):
            h._bind(self.data, [self.ops[0], *self.ops[:-1]])
        changed = bytearray(self.data)
        changed[0x46094] ^= 1
        with self.assertRaisesRegex(ValueError, "handler word"):
            h._bind(changed, self.ops)
        # Even consistent edited bytes and decoder results need the pinned stream.
        other = list(self.ops)
        other[h.PC.index(0x46094)] = h.rt.instruction(bytes(changed), 0x46094)
        with self.assertRaisesRegex(ValueError, "handler digest"):
            h._bind(changed, other)

    def test_link_at_fallthrough_target(self):
        other = list(self.ops)
        pos = h.PC.index(0x46078)
        call = copy(other[pos])
        call.changes = dict(call.changes)
        del call.changes["x30"]
        other[pos] = call
        with self.assertRaisesRegex(ValueError, "handler link write"):
            h._bind(self.data, other)

    def test_partial_or_changed_spill(self):
        for bits, reason in ((32, "transfer type"), (64, "transfer value")):
            spill = copy(self.ops[1])
            spill.memory = list(spill.memory)
            spill.memory[0] = replace(spill.memory[0], value=h.rt.const(0, bits))
            with self.assertRaisesRegex(ValueError, reason):
                h._replay([self.ops[0], spill, *self.ops[2:]], self.entry)

    def test_changed_halfword_byte_lane(self):
        other = copy(self.entry)
        other.memory = dict(other.memory)
        value, _ = other.memory[-199]
        other.memory[-199] = (value, 0)
        with self.assertRaisesRegex(ValueError, "handler byte or lane"):
            h._replay(self.ops, other)


@unittest.skipUnless(AVAILABLE, "requires the ARM64 replay environment")
class Imports(unittest.TestCase):
    def test_independent_targets(self):
        image = fixture()
        for pc, tag, target in ((0x45b98, "call", 0x4457c), (0x408cc, "conditional", 0x408fc),
                                (0x45ff4, "conditional", 0x4602c), (0x45ffc, "page", 0x13000),
                                (0x46028, "branch", 0x46070), (0x46094, "next", 0x46098)):
            self.assertTrue(h._row(image, pc).endswith(f".{tag}, {target:#x}⟩".encode()))

    def test_table_rejects_reordering_and_extra_source(self):
        image = fixture()
        offsets = sorted(pc + 4*i for pc, n in h.TABLE_RANGES for i in range(n))
        rows = [h._row(image, pc) for pc in offsets]
        marker = b"def sites : List Site := [\n  "
        with self.assertRaisesRegex(ValueError, "handler table module"):
            h._table(image, marker+b",\n  ".join(rows)+b"]\n#eval 0\n")
        rows[1] = rows[0]
        with self.assertRaisesRegex(ValueError, "handler table rows"):
            h._table(image, marker+b",\n  ".join(rows)+b"]\n")

    def test_import_closure(self):
        # Isolate source closure from the independent page and table parsers.
        generated = {"LinkedMachImage", "RelocatedTable"}
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        sources = {}
        for key, dependencies in h.MODULES.items():
            if key in generated:
                sources[key] = b"fixture"
            else:
                header = "-- checked-in source\n" + "".join(f"import {k}\n" for k in dependencies)
                sources[key] = header.encode()
                (root / (key+".lean")).write_bytes(sources[key])
        with (
            patch.object(h, "HERE", root),
            patch.object(h.rt.cross, "image_regions", return_value=("fixture", {})),
            patch.object(h.image_integrity, "check_lean") as pages,
            patch.object(h, "_table") as table,
        ):
            h.preflight(b"", sources)
            pages.assert_called_once_with(b"fixture", b"", {})
            table.assert_called_once_with(b"", b"fixture")
            for key in ("HandlerTrace", "HandlerMemory", "HandlerClosed"):
                other = dict(sources)
                del other[key]
                with self.assertRaisesRegex(ValueError, "source inventory"):
                    h.preflight(b"", other)
                with self.assertRaisesRegex(ValueError, "different Lean source"):
                    h.preflight(b"", {**sources, key: sources[key]+b"\n#eval 0\n"})
            shuffled = {"HandlerClosed": sources["HandlerClosed"], **sources}
            with self.assertRaisesRegex(ValueError, "dependency order"):
                h.preflight(b"", shuffled)
            with self.assertRaisesRegex(ValueError, "mutable Lean source"):
                h.preflight(b"", dict(sources, Relocated=bytearray(sources["Relocated"])))
            with self.assertRaisesRegex(ValueError, "source inventory"):
                h.preflight(b"", dict(sources, Extra=b""))


if __name__ == "__main__":
    unittest.main()

