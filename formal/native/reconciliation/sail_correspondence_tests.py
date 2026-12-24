"""Negative controls for the pinned Sail and generated C input readers."""
from importlib.util import find_spec
import os
from pathlib import Path
import re
import unittest

AVAILABLE = all(find_spec(dep) for dep in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import sail_correspondence as audit
    else:
        import sail_correspondence as audit

SAIL = os.environ.get("MAKOTO_TEST_SAIL_SOURCE")
SNAPSHOT = os.environ.get("MAKOTO_TEST_SAIL_SNAPSHOT")


@unittest.skipUnless(AVAILABLE and SAIL and SNAPSHOT, "requires the pinned Sail inputs and solver environment")
class Correspondence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = audit.read_regular(Path(SAIL), 3 << 20, "bad Sail input")
        if audit.sha256(raw).hexdigest() != audit.isa_sail.SHA256:
            raise ValueError("wrong Sail revision")
        cls.source = raw.decode()
        cls.model = audit.hidden_dispatch.model(Path(SNAPSHOT))
        cls.spans = audit.vector_hidden.boundaries(cls.model)
        cls.tables, cls.names, cls.extra = audit.source_tables(cls.source)
        cls.generated = audit.generated_tables(cls.model, cls.spans, cls.names, cls.extra)

    def test_ordered_lists(self):
        for group, rows in self.tables.items():
            decoded = [(tag, mask, val, [(lo, 64-shift) for shift, lo in args])
                       for tag, mask, val, args in self.generated[group]]
            self.assertEqual(rows, decoded)
        self.assertEqual(sum(len(a) for rows in self.tables.values() for _, _, _, a in rows), 5761)
        audit.check_offsets(self.source, self.model, self.spans, self.names)

    def test_source_order(self):
        original = "decode_b_cond_aarch64_instrs_branch_conditional_cond(cond, imm19)"
        self.assertEqual(self.source.count(original), 1)
        swapped = self.source.replace(original, original.replace("cond, imm19", "imm19, cond"))
        tables, _, _ = audit.source_tables(swapped)
        self.assertNotEqual(tables["BranchExcSys"], self.tables["BranchExcSys"])
        with self.assertRaisesRegex(ValueError, "unused or duplicate"):
            audit.source_tables(self.source.replace(original, original.replace(", imm19", ", cond")))
        for statement in ("let cond = 0b0000;", "SEE = 0;"):
            with self.subTest(statement=statement), self.assertRaisesRegex(ValueError, "Sail clause body 69"):
                audit.source_tables(self.source.replace(original, statement+"\n    "+original))
        guarded = "decode_addg_aarch64_instrs_integer_tags_mcaddtag(Xd, Xn, uimm4, op3, uimm6)"
        self.assertEqual(self.source.count(guarded), 1)
        with self.assertRaisesRegex(ValueError, "Sail clause body 26"):
            audit.source_tables(self.source.replace(guarded, "let Xd = Xn;\n        "+guarded))
        with self.assertRaisesRegex(ValueError, "Sail exception predicate"):
            audit.source_tables(self.source.replace("if [__opcode[14]] != 0b0 |", "if true |", 1))

    def test_c_bindings(self):
        lo, hi = self.spans[b"z__DecodeA64_BranchExcSys"]
        cases = audit.generated_cases(self.model[lo:hi].decode(), "BranchExcSys")
        (clause, *flow), = (case for case in cases if "&zSEE, INT64_C(69)" in case[0])

        def read(body):
            call = re.search(r"= (zdecode_\w+)\(([^()]*)\);", body)
            return audit.generated_row(body, call, 69, False, *flow)

        row = read(clause)
        self.assertEqual(row[-1], [(60, 0), (45, 5)])
        for old, new in (("zcond, zimm19", "zimm19, zcond"),
                         ("64 - 19", "64 - 18"), (">> INT64_C(5)", ">> INT64_C(4)")):
            self.assertEqual(clause.count(old), 1)
            self.assertNotEqual(read(clause.replace(old, new)), row)
        for old, new in (("zcond, zimm19", "zcond, zcond"),
                         ("INT64_C(69)", "INT64_C(68)"),
                         ("uint64_t zimm19;", "uint8_t zimm19;"),
                         ("uint64_t zimm19;", "zcond += 1; uint64_t zimm19;"),
                         ("zimm19 = ", "zimm19 = 0; zimm19 = ")):
            with self.assertRaises(ValueError):
                read(clause.replace(old, new))
        with self.assertRaisesRegex(ValueError, "comparison"):
            read(clause.replace("INT64_C(69)", "INT64_C(68)", 1))

    def test_c_dispatch_control(self):
        lo, hi = self.spans[b"z__DecodeA64_BranchExcSys"]
        decoder = self.model[lo:hi].decode()
        cases = list(audit.generated_cases(decoder, "BranchExcSys"))
        clause, successor, finish, exception, _ = cases[5]
        self.assertIn("&zSEE, INT64_C(69)", clause)
        literal = re.findall(r"if \((z\w+)\) \{", clause)[-1]
        tested, = re.findall(r"if \(!\((z\w+)\)\)", clause)
        actual = re.search(r"(\w+) = lt\(zSEE,", clause)[1]
        sliced = audit.vector_hidden.SLICE.search(clause)[1]
        throws, = (c for c, *_ in cases if "&zSEE, INT64_C(67)" in c)
        for body, old, new in ((clause, ">> INT64_C(24)", ">> INT64_C(024)"),
                               (throws, "64 - 26", "64 - 026")):
            self.assertEqual(body.count(old), 1)
            changed = decoder.replace(body, body.replace(old, new))
            with self.subTest(literal=new), self.assertRaisesRegex(ValueError, "octal C decoder literal"):
                audit.generated_group(changed, "BranchExcSys", self.names, self.extra)
        for old, new in (
                (f"goto {successor};", f"goto {cases[6][1]};"),
                (f"goto {successor};", ""),
                (f"if (!({tested}))", f"if (!({literal}))"),
                (f"{tested} = {actual};", f"{tested} = {literal};"),
                (f"{actual} = false;", f"{actual} = true;"),
                (f"uint64_t {sliced};", f"bool {sliced};"),
                (f"bool {literal};", f"bool {literal}; return UNIT;"),
                (clause, clause.replace(f"goto {finish};", f"goto {successor};")),
                (throws, throws.replace(f"goto {exception};", f"goto {finish};")),
                ("zError_Undefined(", "zError_ConstrainedUnpredictable("),
                ("zmergez3var.ztup1 = ", "zmergez3var.ztup1 = 0 * ")):
            self.assertEqual(decoder.count(old), 1)
            self.assertNotEqual(old, new)
            with self.assertRaises(ValueError):
                audit.generated_group(decoder.replace(old, new), "BranchExcSys", self.names, self.extra)

    def branch_inputs(self, tag):
        name, = (name for name, (_, ordinal) in self.names.items() if ordinal == tag)
        lo, hi = self.spans[name.encode()]
        generated = self.model[lo:hi].decode()
        start = self.source.index("\nfunction "+name[1:].replace("zz", "z")+" (")
        sail = self.source[start:self.source.index("\n}", start)]
        audit.check_offset(sail, generated, tag)
        return sail, generated

    def test_branch_dataflow(self):
        sail, generated = self.branch_inputs(69)
        for old, new in (("<< 2", "<< 1"), ("UINT64_C(21)", "UINT64_C(20)"),
                         ("INT64_C(64)", "INT64_C(32)"), ("sign_extend(", "zero_extend("),
                         ("zcondition = zcond;", "zcondition = 0;"),
                         ("zcondition = zcond;", "zcondition = zcond; zoffset += 4;"),
                         ("zcondition = zcond;", "return UNIT; zcondition = zcond;"),
                         ("uint64_t zoffset;", "uint8_t zoffset;"),
                         ("uint64_t zoffset;", "zimm19 = 0; uint64_t zoffset;"),
                         ("zcondition, zoffset", "zoffset, zcondition")):
            self.assertEqual(generated.count(old), 1)
            with self.assertRaises(ValueError):
                audit.check_offset(sail, generated.replace(old, new), 69)
        with self.assertRaisesRegex(ValueError, "Sail offset"):
            audit.check_offset(sail.replace("@ 0b00", "@ 0b01"), generated, 69)

    def test_relative_operands(self):
        for tag, old, new in (
                (67, "zBranchType_DIRCALL", "zBranchType_DIR"),
                (68, "zop == UINT64_C(0b1)", "zop == UINT64_C(0b0)"),
                (68, "if (have_exception)", "if (!have_exception)"),
                (117, "zRt, UINT64_C(5)", "zRt, UINT64_C(4)"),
                (117, "zop == UINT64_C(0b0)", "zop == UINT64_C(0b1)"),
                (118, "zsf == UINT64_C(0b1)", "zop == UINT64_C(0b1)"),
                (118, "INT64_C(32)", "INT64_C(64)"),
                (1009, "zb5 << 5", "zb5 << 4"),
                (1009, "zbit_val = zop;", "zbit_val = zb5;"),
                (1009, "uint64_t zb40, uint64_t zop", "uint64_t zop, uint64_t zb40")):
            with self.subTest(tag=tag, old=old):
                sail, generated = self.branch_inputs(tag)
                self.assertEqual(generated.count(old), 1)
                with self.assertRaises(ValueError):
                    audit.check_offset(sail, generated.replace(old, new), tag)

    def test_relative_source(self):
        for tag, old, new in (
                (67, "BranchType_DIRCALL", "BranchType_DIR"),
                (68, "(imm26, op)", "(op, imm26)"),
                (69, "bits(4) = cond;", "bits(4) = 0b0000;"),
                (117, "UInt(Rt)", "UInt(sf)"),
                (118, "op == 0b0", "op == 0b1"),
                (1009, "b5 @ b40", "b40 @ b5")):
            with self.subTest(tag=tag, old=old):
                sail, generated = self.branch_inputs(tag)
                self.assertEqual(sail.count(old), 1)
                with self.assertRaises(ValueError):
                    audit.check_offset(sail.replace(old, new), generated, tag)

    def test_fail_closed(self):
        for tag in (661, *sorted(self.extra)):
            word, = (v for rows in self.tables.values() for t, _, v, _ in rows if t == tag)
            with self.assertRaisesRegex(ValueError, "extra predicate"):
                audit.inventory(self.tables, self.extra, [(0, word)])
        with self.assertRaisesRegex(ValueError, "inventory"):
            audit.inventory(self.tables, self.extra, [(0, 0xd65f03c0)])


if __name__ == "__main__":
    unittest.main()
