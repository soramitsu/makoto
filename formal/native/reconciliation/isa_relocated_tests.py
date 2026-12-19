"""Small checks for the counter continuation without a linked executable."""
from importlib.util import find_spec
import struct
import unittest

AVAILABLE = all(find_spec(n) is not None for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import isa_relocated as r, isa_layout, qualify_collected as q
    else:
        import isa_relocated as r
        import isa_layout
        import qualify_collected as q


@unittest.skipUnless(AVAILABLE, "requires the external architecture tools")
class Counter(unittest.TestCase):
    def setUp(self):
        self.data = bytearray(0x21934)
        words = (0xf82a0129, 0xb7f821e9, 0xaa0403f7, 0xaa0303f3, 0xaa0003e8, 0xf00001e0,
                 0x91300000, 0xf9400009, 0xd63f0120, 0x910063e8, 0x90000009, 0x9130c129,
                 0xa90327e8, 0x910023e8, 0xd0ffff89, 0x912cc129, 0xa90427e8, 0x90000181,
                 0x9125f421, 0x94008b24)
        for pc, word in zip(r.PC, words, strict=True):
            struct.pack_into("<I", self.data, pc, word)
        self.ops = r.extra(bytes(self.data))
        regs = dict(r.rt.mem.SAVED, sp=r.STACK-608, x0=r.STACK-368, x3=r.rt.const(1),
                    x4=r.rt.const(0), x9=r.rt.const(r.BASE+0x60cd0), x10=r.rt.const(1))
        self.entry = r.rt.mem.State(regs, {}, ())

    def test_effects_and_controls(self):
        model = r.sl.Model()
        for op in self.ops:
            r.sl.compare(model, bytes(op.ins.bytes), op)
        r.continuation(self.entry, self.ops)
        self.assertEqual(len(r.controls(self.data, self.entry, self.ops, model)), 7)
        self.assertEqual(self.entry.memory, {})

    def test_missing_or_swapped(self):
        for ops in (self.ops[:-1], self.ops[::-1]):
            with self.assertRaisesRegex(ValueError, "pc sequence"):
                r.continuation(self.entry, ops)

    def test_wrong_increment(self):
        self.entry.regs["x10"] = r.rt.const(2)
        with self.assertRaisesRegex(ValueError, "atomic increment"):
            r.continuation(self.entry, self.ops)

    def test_wrong_atomic_width(self):
        struct.pack_into("<I", self.data, r.PC[0], 0xb82a0129)
        with self.assertRaisesRegex(ValueError, "unknown atomic operation"):
            r.extra(bytes(self.data))

    def test_relocated_separation(self):
        spans = [(k, 0, size, k in isa_layout.WRITABLE)
                 for k, (size, _) in isa_layout.OBJECTS.items() if k != "image"]
        result = isa_layout.addresses(spans, shared=True)
        self.assertEqual(result["separated_pairs"], 33)
        with self.assertRaisesRegex(ValueError, "read-only destination"):
            isa_layout.addresses(spans+[("image", 0x60cd0, 0x60cd8, True)], shared=True)

    def test_summary_rejects_reassigned_sites_and_boundary(self):
        ids = dict(image_sha256="chain", batch_sha256="loop")
        prior = dict(ids, architecture=dict(words=1448, pcode=9023, local_paths=1575,
                                           certificates=47, rejected=21, stack_bytes=912))
        handler = dict(r.handler_binding.EXPECTED, rejected=list(range(6)))
        prefix = dict(ids, sla=r.sl.SLA, sail=dict(sha256=r.sail.SHA256), stop_pc=r.PC[0],
                      regions={"handler": dict(sha256=handler["sha256"])})
        extra = dict(sla=r.sl.SLA, sail=r.sail.SHA256, words=20, pcode=77, local_paths=21,
                     first_masks={str(k): v for k, v in r.MASKS.items()}, rejected=list(range(7)),
                     certificate=["cnf", "rup"])
        modules = {k: dict(theorems=names.split()) for k, (_, names) in r.PRINTS.items()}
        layout = dict(stack_bytes=912, separated_pairs=33, counter=0x60cd0, resolver_slot=0x60c00)
        report = dict(ids, extension=extra, words=1468, kinds=r.KINDS, layout=layout, handler=handler,
                      modules=modules, lean="fixture", boundaries=r.BOUNDARIES)
        self.assertEqual(q.attach_relocated(prior, prefix, report)["relocated"]["reports"], 33)
        for change in (dict(words=1467), dict(kinds=dict(r.KINDS, ret=4, indirect=2)),
                       dict(boundaries=dict(r.BOUNDARIES, high=0x445c4)),
                       dict(extension=dict(extra, first_masks={"525": 20})),
                       dict(extension=dict(extra, certificate=[]))):
            with self.assertRaisesRegex(ValueError, "counter checks"):
                q.attach_relocated(prior, prefix, {**report, **change})
        for change, reason in ((dict(batch_sha256="other"), "relocated input"),
                               (dict(handler=dict(handler, loads=7)), "handler trace"),
                               (dict(handler=dict(handler, rejected=[])), "handler trace"),
                               (dict(modules={}), "relocation proof"),
                               (dict(layout=dict(layout, separated_pairs=23)), "runtime layout")):
            with self.assertRaisesRegex(ValueError, reason):
                q.attach_relocated(prior, prefix, {**report, **change})


if __name__ == "__main__":
    unittest.main()

