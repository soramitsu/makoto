"""Mutation checks for the grouped proof and measurement joins."""
from copy import deepcopy
from importlib.util import find_spec
import json
from pathlib import Path
import unittest

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import vector_verify as v
        from . import vector_replicas as replicas
    else:
        import vector_verify as v
        import vector_replicas as replicas

ROOT = Path(__file__).resolve().parents[3]/"target/services-02/niuepay-machine/vector"


@unittest.skipUnless(AVAILABLE, "external verification environment required")
class HelperBytes(unittest.TestCase):
    def setUp(self):
        self.batch = bytearray(422*4)
        self.scalar = bytearray(1527*4)
        self.scalar[:64] = bytes.fromhex("0078016e")*16
        self.batch[258*4:259*4] = bytes.fromhex("591c612e")

    def test_original_bytes_and_index(self):
        generated = v.helper_bytes(self.batch, self.scalar)
        self.assertIn(b"(258, 89, 28, 97, 46)", generated)
        self.assertIn(b"(15, 0, 120, 1, 110)", generated)
        # Register and immediate edits survive projection for Lean to check.
        self.scalar[1] ^= 8
        self.scalar[2] ^= 1
        self.assertIn(b"(0, 0, 112, 0, 110)", v.helper_bytes(self.batch, self.scalar))

    def test_missing_or_extra_ext(self):
        with self.assertRaisesRegex(ValueError, "incomplete EXT"):
            v.helper_bytes(self.batch, self.scalar[4:]+bytes(4))
        self.scalar[64:68] = self.scalar[:4]
        with self.assertRaisesRegex(ValueError, "incomplete EXT"):
            v.helper_bytes(self.batch, self.scalar)

    def test_truncated(self):
        for b, s in ((self.batch[:-1], self.scalar), (self.batch, self.scalar[:-1])):
            with self.assertRaisesRegex(ValueError, "wrong helper region size"):
                v.helper_bytes(b, s)


@unittest.skipUnless(AVAILABLE, "external verification environment required")
class Study(unittest.TestCase):
    def setUp(self):
        metric = dict(balanced=1.4, interval95=(0.95, 1.7), makoto_first=1.96, rust_first=1)
        self.row = dict(sha256="0"*64, wins=90, pooled=True, balanced=True, cpu_balanced=True,
                        diagnostic=dict(cpu=deepcopy(metric), wall=metric, over_twice_cpu=0))
        self.blocks = {f"{i}/{run}/{key}": deepcopy(self.row)
                       for i in (1, 2) for run in ("first", "repeat")
                       for key in v.studies.consistency.gate.WORKLOADS}
        self.report = dict(samples=120, pairs=4320, joint=36, blocks=self.blocks,
                           builds=[dict(images=deepcopy(x)) for x in v.studies.IMAGES])

    def test_no_substitution(self):
        self.report["builds"].reverse()
        with self.assertRaisesRegex(ValueError, "different measured images"):
            v.studies.validate(self.report)

    def test_balanced_miss(self):
        key = next(iter(self.blocks))
        self.blocks[key]["balanced"] = False
        with self.assertRaisesRegex(ValueError, "comparison count"):
            v.studies.validate(self.report)
        self.report["joint"] = 35
        self.assertEqual(v.studies.validate(self.report)["misses"], {key: ["balanced"]})

    def test_consistency_requires_each_clock_order(self):
        passes = v.studies.blocked.consistent
        self.assertFalse(passes(self.report))  # Parity with Rust first.
        for record in self.blocks.values():
            for clock in ("wall", "cpu"):
                record["diagnostic"][clock]["rust_first"] = 1.1
        self.assertTrue(passes(self.report))
        block = next(iter(self.blocks.values()))
        for clock in ("wall", "cpu"):
            for order in ("makoto_first", "rust_first"):
                results = block["diagnostic"][clock]
                original = results[order]
                for value in (0.99, 1, float("nan"), float("inf")):
                    results[order] = value
                    self.assertFalse(passes(self.report))
                results[order] = original
        block["cpu_balanced"] = False
        self.assertFalse(passes(self.report))
        block["cpu_balanced"] = True
        self.report["samples"] = 600
        self.assertFalse(passes(self.report))

    def test_shape_and_identity(self):
        first = v.studies.validate(self.report)
        self.assertEqual(first["execution_order"]["wall"]["rust_first"]["passed"], 0)
        self.assertEqual(first["execution_order"]["cpu"]["makoto_first"]["passed"], 36)
        key = next(iter(self.blocks))
        self.blocks[key]["sha256"] = "1"*64
        self.assertNotEqual(first["identity"], v.studies.validate(self.report)["identity"])
        del self.blocks[key]
        with self.assertRaisesRegex(ValueError, "comparison protocol"):
            v.studies.validate(self.report)

    def test_repeated_order_diagnostics(self):
        self.assertEqual(len(replicas.failures(self.blocks)), 36)
        for record in self.blocks.values():
            for clock in ("wall", "cpu"):
                record["diagnostic"][clock]["rust_first"] = 1.25
        self.assertFalse(replicas.failures(self.blocks))
        name = next(iter(self.blocks))
        row = self.blocks[name]
        row["diagnostic"]["cpu"]["makoto_first"] = 0.999
        row["diagnostic"]["wall"]["rust_first"] = 1.0
        self.assertEqual(replicas.failures(self.blocks),
                         {name: ["wall.rust_first", "cpu.makoto_first"]})
        self.assertFalse(v.studies.blocked.consistent(self.report))

    def test_repeated_image_binding(self):
        images = deepcopy(v.studies.IMAGES)
        images[0]["chain"] = "f"*64
        with self.assertRaisesRegex(ValueError, "different measured images"):
            v.studies.validate(self.report, images=images)


@unittest.skipUnless(AVAILABLE and (ROOT/"chain.json").is_file(), "requires retained chain checks")
class Bindings(unittest.TestCase):
    # Only test the binding checks on archived reports. Production replay
    # regenerates these structures without trusting the archived JSON.
    def setUp(self):
        self.data = json.loads((ROOT/"chain.json").read_bytes())
        self.links = self.data.pop("links")
        self.assertEqual(v.check_report(self.links, "chain", self.data)["words"], 2428)

    def test_call_target(self):
        self.data["paths"]["commit"]["scalar_entry"] += 4
        with self.assertRaisesRegex(ValueError, "wrong scalar function"):
            v.check_report(self.links, "chain", self.data)

    def test_ledger_layout(self):
        self.data["paths"]["commit"]["checks"]["merge"].remove("loop layout")
        with self.assertRaisesRegex(ValueError, "unbound grouped batch"):
            v.check_report(self.links, "chain", self.data)

    def test_rebuilt_sections(self):
        self.links[1]["comparison"]["sections"] -= 1
        with self.assertRaisesRegex(ValueError, "different linked sections"):
            v.check_report(self.links, "chain", self.data)

    def test_impossible_paths(self):
        self.data["paths"]["scalar"]["guards"].pop()
        with self.assertRaisesRegex(ValueError, "incomplete scalar refinement"):
            v.check_report(self.links, "chain", self.data)

    def test_vset(self):
        self.data["isa"]["sleigh"]["explicit_v_set"].pop("278")
        with self.assertRaisesRegex(ValueError, "instruction coverage"):
            v.check_report(self.links, "chain", self.data)

    def test_wrong_retail(self):
        self.data["retail"]["totals"][-1] += 1
        with self.assertRaisesRegex(ValueError, "retail execution"):
            v.check_report(self.links, "chain", self.data)

    def test_omitted_region(self):
        self.data["caller_isa"]["sleigh"]["regions"].pop("counter")
        with self.assertRaisesRegex(ValueError, "incomplete independent comparison"):
            v.check_report(self.links, "chain", self.data)

    def test_wrong_decoder(self):
        self.data["fields"]["masks"].popitem()
        with self.assertRaisesRegex(ValueError, "different operand evidence"):
            v.check_report(self.links, "chain", self.data)


if __name__ == "__main__":
    unittest.main()
