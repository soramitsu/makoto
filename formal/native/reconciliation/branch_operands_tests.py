"""Expression provenance controls with synthetic symbolic branch events."""
import json
import os
from pathlib import Path
import unittest

if __package__:
    from . import branch_operands as driver, branch_operands_source as reader
else:
    import branch_operands as driver
    import branch_operands_source as reader

z = reader.z
BUNDLE = os.environ.get("MAKOTO_TEST_CORRESPONDENCE")
SAIL = os.environ.get("MAKOTO_TEST_SAIL_SOURCE")
SNAPSHOT = os.environ.get("MAKOTO_TEST_SAIL_SNAPSHOT")


def conditional(test, other, call=("X_read", 17, 32)):
    target = z.BitVec("pc", 64) + 228
    return {(True,): ([call, ("BranchTo", target, 128, True)], [test]),
            (False,): ([call, ("BranchNotTaken", 128, True)], [other])}


class BranchOperandTests(unittest.TestCase):
    def test_prefix_reports(self):
        lines = ["'NiuePay.BranchPrefixes."+n+"' depends on axioms: [propext, "
                 + ("" if n == "count" else "Classical.choice, ") + "Quot.sound]"
                 for n in ("cut", "count", "paired", "retail")]
        report = "\n".join(lines)
        driver.verify_prefixes(report)
        for bad in (report.replace("paired", "cut"), report.replace("propext", "sorryAx"),
                    "\n".join(lines[:-1]), "\n".join(reversed(lines)), report+"\nwarning"):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "prefix conclusions"):
                driver.verify_prefixes(bad)

    def test_general_reports(self):
        valid = {}
        for name, labels in (("BranchArbitrary", ("enabled", "retire", "advance", "paired")),
                             ("BranchTransfer", ("arbitrary", "reset", "landing", "retail"))):
            valid[name] = "\n".join(f"'NiuePay.{name}.{label}' depends on axioms: [propext, "
                                    + ("" if label == "reset" else "Classical.choice, ") + "Quot.sound]"
                                    for label in labels)
        driver.verify_general(valid)
        for key, report in valid.items():
            with self.assertRaisesRegex(ValueError, "missing general"):
                driver.verify_general({key: report})
            for bad in (report.replace("propext", "sorryAx"), report+"\nwarning",
                        report.rsplit("\n", 1)[0], report.split("\n", 1)[1]):
                with self.assertRaisesRegex(ValueError, "unexpected theorem"):
                    driver.verify_general(valid | {key: bad})

    def test_reply(self):
        word = z.BitVec("reply_0", 32)
        pred = z.Extract(0, 0, word) == 1
        self.assertEqual(reader.program(conditional(pred, pred), False), ".test ⟨228, false⟩ 17 32 0 true")
        with self.assertRaisesRegex(ValueError, "different test on opposite arm"):
            reader.program(conditional(pred, z.Extract(1, 1, word) == 1), False)
        stale = z.Extract(0, 0, z.BitVec("reply_1", 32)) == 1
        with self.assertRaisesRegex(ValueError, "different bit source"):
            reader.program(conditional(stale, stale), False)
        with self.assertRaisesRegex(ValueError, "different bit source"):
            reader.program(conditional(pred, pred, ("X_read", 17, 64)), False)

    def test_paths(self):
        guard = z.Bool("test_0")
        first = ("ConditionHolds", z.BitVecVal(1, 4))
        paths = conditional(guard, guard, first)
        self.assertEqual(reader.program(paths, False), ".flags ⟨228, false⟩ 1")
        with self.assertRaisesRegex(ValueError, "unexpected conditional paths"):
            reader.program({(True,): paths[(True,)]}, False)
        with self.assertRaisesRegex(ValueError, "different condition reply"):
            reader.program(conditional(guard, z.Bool("test_1"), first), False)
        paths[(True,)][0].append(("BranchNotTaken", 128, True))
        with self.assertRaisesRegex(ValueError, "unexpected conditional effects"):
            reader.program(paths, False)

    def test_mask_and_link(self):
        pc = z.BitVec("pc", 64)
        def call(mask, link):
            return {(): ([("X_set", 30, 64, link), ("BranchTo", (pc+8) & mask, 129, False)], [])}
        self.assertEqual(reader.program(call(-1, pc+4), True), ".call ⟨8, true⟩ 30 64 4")
        with self.assertRaisesRegex(ValueError, "invalid relative address mask"):
            reader.program(call(-2, pc+4), True)
        with self.assertRaisesRegex(ValueError, "expected addition to PC"):
            reader.program(call(-1, z.BitVec("reply_0", 64)+4), True)
        with self.assertRaisesRegex(ValueError, "expected width"):
            reader.program(call(-1, pc+z.BitVec("offset", 64)), True)

    def test_gcs_call(self):
        name = reader.NAMES[4]
        sail = f"""function {name} (branch_type, offset) = {{
    if HaveGCS() & GCSPCREnabled(PSTATE.EL) then {{
        AddGCSRecord(PC_read() + 4)
    }};
    X_set(30, 64) = PC_read() + 4;
    BranchTo(PC_read() + offset, branch_type, false)
}}"""
        generated = f"""unit z{name}(enum zBranchType zbranch_type, uint64_t zoffset)
{{
    if (zHaveGCS(UNIT) && zGCSPCREnabled(zPSTATE.zEL)) {{
        zAddGCSRecord(z_PC + UINT64_C(4));
        if (have_exception) return UNIT;
    }}
    zX_set(INT64_C(30), INT64_C(64), z_PC + UINT64_C(4));
    return zBranchTo((z_PC + zoffset) & UINT64_C(0xFFFFFFFFFFFFFFFF), zbranch_type, false);
}}"""
        args = (129, 64)
        baseline = reader.read_pair((sail, generated), 4, args)[0]
        self.assertEqual(reader.feature_check((sail, generated), 4, args, baseline), 1)
        with self.assertRaisesRegex(ValueError, "wrong active GCS argument to AddGCSRecord"):
            reader.feature_check((sail.replace("AddGCSRecord(PC_read() + 4)",
                                               "AddGCSRecord(PC_read() + 8)"), generated),
                                 4, args, baseline)
        with self.assertRaisesRegex(ValueError, "wrong active GCS event order"):
            reader.feature_check((sail, generated.replace("have_exception", "have_exception && false")),
                                 4, args, baseline)
        with self.assertRaisesRegex(ValueError, "bad GCS EL"):
            reader.feature_check((sail, generated.replace("zPSTATE.zEL", "zEL0")), 4, args, baseline)

    def test_gcs_return(self):
        name = reader.NAMES[5]
        sail = f"""function {name} (branch_type, m, n, pac, source_is_sp, use_key_a) = {{
    target : bits(64) = X_read(n, 64);
    if HaveGCS() & GCSPCREnabled(PSTATE.EL) then {{
        target = LoadCheckGCSRecord(target, GCSInstType_PRET);
        SetCurrentGCSPointer(GetCurrentGCSPointer() + 8)
    }};
    BTypeNext = 0b00;
    BranchTo(target, branch_type, false)
}}"""
        generated = f"""unit z{name}(enum zBranchType zbranch_type, int64_t zm, int64_t zn,
                              bool zpac, bool zsource_is_sp, bool zuse_key_a)
{{
    uint64_t ztarget;
    ztarget = zX_read(zn, INT64_C(64));
    if (zHaveGCS(UNIT) && zGCSPCREnabled(zPSTATE.zEL)) {{
        ztarget = zLoadCheckGCSRecord(ztarget, zGCSInstType_PRET);
        if (have_exception) return UNIT;
        zSetCurrentGCSPointer(zGetCurrentGCSPointer(UNIT) + UINT64_C(8));
    }}
    zBTypeNext = UINT64_C(0b00);
    return zBranchTo(ztarget, zbranch_type, false);
}}"""
        args = (130, 0, 30, 0, 0, 1)
        baseline = reader.read_pair((sail, generated), 5, args)[0]
        self.assertEqual(reader.feature_check((sail, generated), 5, args, baseline), 1)
        stale = (sail.replace("target = LoadCheck", "LoadCheck"),
                 generated.replace("ztarget = zLoadCheck", "zLoadCheck"))
        with self.assertRaisesRegex(ValueError, "wrong active GCS argument to BranchTo"):
            reader.feature_check(stale, 5, args, baseline)
        with self.assertRaisesRegex(ValueError, "wrong active GCS argument to SetCurrentGCSPointer"):
            reader.feature_check((sail, generated.replace("UINT64_C(8)", "UINT64_C(0)")),
                                 5, args, baseline)
        with self.assertRaisesRegex(ValueError, "wrong active GCS argument to LoadCheckGCSRecord"):
            reader.feature_check((sail.replace("PRET", "PRETAA"), generated), 5, args, baseline)

    @unittest.skipUnless(BUNDLE and SAIL and SNAPSHOT, "requires evidence and pinned Sail and C")
    def test_gcs_bodies(self):
        raw = driver.read(Path(BUNDLE)/"arm64"/"observations.json", 1 << 20, "missing observations")
        self.assertEqual(driver.digest(raw), driver.bodies.OBSERVATIONS)
        obs = json.loads(raw)
        pairs = reader.inputs(Path(SAIL), Path(SNAPSHOT), obs)
        _, counts = reader.observed(pairs, obs)
        self.assertEqual(counts["gcs_queries"], 20)
        both = {"recordLink", "noRecord", "returnKind", "returnSource", "uncheckedReturn",
                "pointerStride", "pointerOrigin", "noLoad"}
        expected = {(name, side) for name in both for side in ("sail", "generated", "both")}
        expected.update((name, "generated") for name in
                        ("noExceptionCheck", "continueAfterCallFault", "continueAfterReturnFault"))
        self.assertCountEqual(reader.gcs_controls(pairs), expected)

    @unittest.skipUnless(BUNDLE, "requires the evidence directory")
    def test_pins(self):
        root = Path(BUNDLE)
        arm = root/"arm64"/"operands"
        _, prior, memory, branch, _ = driver.branch_replay.inputs(root)
        deps = prior | memory | branch
        files = driver.extension((arm/"branch-operands.json").read_bytes(), deps)
        reports = json.loads((arm/"operand-reports.json").read_bytes())
        driver.verify(reports)
        for name in driver.ORDER:
            with self.assertRaisesRegex(ValueError, "different operand extension"):
                driver.extension(driver.canonical(files | {name: files[name]+" "}), deps)
            with self.assertRaisesRegex(ValueError, "changed operand replay"):
                driver.verify(reports | {name: reports[name]+" "})


if __name__ == "__main__":
    unittest.main()
