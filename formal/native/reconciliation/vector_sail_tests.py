"""Transport, trial and report regressions for the Sail replay."""
from importlib.util import find_spec
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import vector_sail as sail
        from . import vector_sail_retail as retail
    else:
        import vector_sail as sail
        import vector_sail_retail as retail

ARCHIVE = Path(__file__).resolve().parents[3]/"target/services-02/niuepay-machine/vector"


@unittest.skipUnless(AVAILABLE, "requires external verification libraries")
class Adapter(unittest.TestCase):
    def test_untrusted_snapshot(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            path = root/"snapshot"
            path.write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "wrong Arm emulator"):
                sail.prepare(path, root, root)
            self.assertFalse((root/"armv9.c").exists())

    def test_round_trip(self):
        # Exercise the high limbs and both register banks at the wire boundary.
        pc, data = 1 << 32, 2 << 32
        q = (1 << 127)+10
        before = dict(x0=7, x30=pc+64, sp=data+256, nzcv=0xa0000000, q31=q)
        regs = sail.pack(7, *([0]*29), pc+64, data+256, 0xa0000000)
        vectors = bytes(16*31)+q.to_bytes(16, "little")
        packet = sail.pack(0x5341494c, 1, pc+4)+regs+vectors+b"xyz"
        proc = SimpleNamespace(stdin=BytesIO(), stdout=BytesIO(packet))
        n, after, out = sail.Machine(proc).run(pc, 0, 1, before, [(data, b"xyz")], [(data, 3)])
        self.assertEqual((n, after["pc"], out), (1, pc+4, [b"xyz"]))
        self.assertEqual({k: after[k] for k in before}, before)
        self.assertEqual(proc.stdin.getvalue(), sail.pack(pc, 0, 1, 1, 1)+regs+vectors+
                         sail.pack(data, 3, data, 3)+b"xyz")

    def test_short_reply_and_extra_step(self):
        for response in (b"", sail.pack(0x5341494c, 2, 12), sail.pack(0, 1, 8)):
            proc = SimpleNamespace(stdin=BytesIO(), stdout=BytesIO(response))
            with self.assertRaises(ValueError):
                sail.Machine(proc).run(4, 0, 1, {}, [], [])

    def test_unknown_register(self):
        for regs in ({"x31": 0}, {"nzcv": 2}, {"pc": 12}):
            with self.assertRaisesRegex(ValueError, "register inputs"):
                sail.Machine(None).run(4, 0, 1, regs, [], [])

    def test_upper_bits(self):
        steps = sail.vector_sail_steps
        effect, = sail.vector_isa.decode({"case": (1 << 32, bytes.fromhex("591c612e"))})["case"]
        trial = next(steps.cross.trials(steps.cross.SEED))
        _, expected, _, _, data, _, _ = steps._prepare(effect, 0, trial)
        self.assertLess(expected["q25"], 1 << 64)
        expected["q25"] |= 1 << 127
        wrong = SimpleNamespace(run=lambda *args: (1, expected, data))
        with self.assertRaisesRegex(steps.cross.Difference, "q25"):
            steps._step(wrong, effect, 0, trial, "BSL")

    def test_required_cases(self):
        batch = sail.vector_sail_batch
        rows = list(batch.cases(False))
        self.assertEqual(len(rows), 12)
        results = {name: batch.execution.reference(values, opening,
                   [len(values)+int(i == bad) for i in range(8)])[:2]
                   for name, values, opening, bad in rows}
        self.assertEqual(results, batch.REQUIRED)

    def test_alternating_stops(self):
        # Increment X0, then branch back. Each stop becomes the next start.
        cpu = retail.uc.Uc(retail.uc.UC_ARCH_ARM64, retail.uc.UC_MODE_ARM)
        cpu.mem_map(0x1000, 4096)
        cpu.mem_write(0x1000, bytes.fromhex("00040091 ffffff17"))
        for expected in range(1, 4):
            retail.run_until(cpu, 0x1000, 0x1004, 8)
            self.assertEqual(cpu.reg_read(retail.regs["x0"]), expected)
            retail.run_until(cpu, 0x1004, 0x1000, 8)
        with self.assertRaisesRegex(ValueError, "missed caller boundary"):
            retail.run_until(cpu, 0x1000, 0x1010, 4)

    def test_changed_caller_state(self):
        state = dict.fromkeys(retail.regs, 0)
        retail.boundary(state, state, [b"abc"], [b"abc"])
        for key in ("x0", "x30", "q31", "pc", "sp", "nzcv"):
            with self.assertRaisesRegex(ValueError, "different retail caller"):
                retail.boundary(state, dict(state, **{key: 1}), [], [])
        with self.assertRaisesRegex(ValueError, "different retail bytes"):
            retail.boundary(state, state, [b"abc"], [b"abd"])


@unittest.skipUnless(AVAILABLE and (ARCHIVE/"sail-single.json").is_file(), "requires Sail trials")
class Joined(unittest.TestCase):
    def setUp(self):
        self.reports = json.loads((ARCHIVE/"sail-single.json").read_bytes())["links"]
        self.assertEqual(sail.summary(self.reports)["whole_calls"], 24)

    def test_mixed_versions(self):
        self.reports["chain"]["images"].reverse()
        with self.assertRaisesRegex(ValueError, "wrong image"):
            sail.summary(self.reports)

    def test_incomplete_single_step(self):
        self.reports["chain"]["caller"]["regions"]["counter"]["steps"] -= 1
        with self.assertRaisesRegex(ValueError, "incomplete single-step"):
            sail.summary(self.reports)

    def test_lost_error(self):
        self.reports["chain"]["batches"]["trials"][-1]["status"] = 0
        with self.assertRaisesRegex(ValueError, "incomplete batch"):
            sail.summary(self.reports)

    def test_lost_wrap(self):
        self.reports["chain"]["diagnostic"]["final"] = 1
        with self.assertRaisesRegex(ValueError, "missing Sail counter"):
            sail.summary(self.reports)

    def test_different_ledger(self):
        self.reports["slices"]["batches"]["trials"][1]["ledger_sha256"] = "0"*64
        with self.assertRaisesRegex(ValueError, "different batch results"):
            sail.summary(self.reports)

    @unittest.skipUnless((ARCHIVE/"sail.json").is_file(), "requires extended Sail results")
    def test_all_extended_branches(self):
        report = json.loads((ARCHIVE/"sail.json").read_bytes())
        self.assertEqual(sail.summary(report["links"]), report)
        report["links"]["chain"]["caller"]["regions"]["handler"]["both_outcomes"] -= 1
        with self.assertRaisesRegex(ValueError, "missing branch coverage"):
            sail.summary(report["links"])

    @unittest.skipUnless((ARCHIVE/"chain.json").is_file(), "requires linked reports")
    def test_same_machine_regions(self):
        # Regression on the archives only. The two production replayers
        # independently re-extract the code and never import these verdicts.
        for kind, report in self.reports.items():
            machine = json.loads((ARCHIVE/(kind+".json")).read_bytes())
            self.assertEqual(report["images"], [v["image_sha256"] for v in machine["links"]])
            self.assertEqual(report["batches"]["hashes"], machine["isa"]["hashes"])
            if kind == "chain":
                ref = machine["caller_isa"]["sleigh"]["regions"]
                actual = report["caller"]["regions"]
                self.assertEqual(ref.keys(), actual.keys())
                for name, region in ref.items():
                    self.assertEqual(region["words"], actual[name]["words"])
                    self.assertEqual(region["sha256"], actual[name]["sha256"])


if __name__ == "__main__":
    unittest.main()
