"""Offline regression tests for holdout trial replay using synthetic clocks."""
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import seed_timing as timing


def schedule():
    names = ["retail", "balanced", "payment95", "maintenance95", "carry"]
    for i, start in enumerate((0, 2, 4)):
        for name in names[start:] + names[:start]:
            label = f"makoto/reconciliation/holdout/v1/{name}/{i}".encode("ascii")
            seed = int.from_bytes(sha256(label).digest()[:8], "big")
            yield name, i + 1, seed


class SeedTiming(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.out = self.root / "study"
        self.out.mkdir()
        self.rows = []
        messages = []
        prefixes = [timing.PREFIXES]
        for i, (name, _, seed) in enumerate(schedule()):
            messages.append(f"{name} {seed} 4 pairs, 16 batches per arm, all snapshots agree")
            for lo in range(0, 1_000_000, 65_535):
                hi = min(lo + 65_535, 1_000_000)
                n = hi - lo
                prefixes.append(f"{name},{seed},{lo},{hi},{n},0,0,0,0,0,0,{n},{n},0")
            for trial, order in enumerate(("MR", "RM", "RM", "MR"), 1):
                # Makoto wins elapsed and loses CPU. Each ledger has a distinct stream.
                scale = (i + 1) * 1_000_000
                self.rows.append([name, seed, trial, order, scale, 2 * scale, scale, scale // 2])
        self.prefixes = self.out / "prefixes.csv"
        self.prefixes.write_text("\n".join(prefixes) + "\n", encoding="ascii")
        self.transcript = self.out / "measurement.log"
        self.transcript.write_text("\n".join(messages) + "\n", encoding="ascii")
        # Pin just the small fixture for this test. Subsequent changes must be rejected.
        self.enterContext(patch.object(timing, "EXPECTED", timing.digest(self.prefixes)))
        self.enterContext(patch("subprocess.run", side_effect=AssertionError("unexpected execution")))

    def write(self, rows, header=timing.TRIALS):
        lines = [header, *(",".join(map(str, row)) for row in rows)]
        (self.out / "trials.csv").write_text("\n".join(lines) + "\n", encoding="ascii")

    def read(self):
        self.write(self.rows)
        return timing.summarize(self.out, 4)

    def test_schedule_and_diagnostics(self):
        report = self.read()
        self.assertTrue(report["faster"])
        self.assertEqual((report["pairs"], report["snapshots"]), (60, 240))
        observed = [(r["mix"], r["round"], r["seed"]) for r in report["runs"]]
        self.assertEqual(observed, list(schedule()))
        first = report["runs"][0]
        self.assertEqual(first["over_twice_cpu"], 4)
        self.assertEqual(first["wall"]["pooled"], 2)
        self.assertEqual(first["cpu"]["pooled"], 0.5)
        self.assertEqual(first["wall"]["saved_ns_per_row"], 1)
        self.assertEqual(first["cpu"]["saved_ns_per_row"], -0.5)
        self.assertIsNone(first["wall"]["interval95"])

    def test_gate_requires_majority(self):
        # A favorable median and two ties cannot pass with just two wins.
        self.rows[1][5] = self.rows[2][5] = 1_000_000
        report = self.read()
        first = report["runs"][0]["wall"]
        self.assertEqual((first["pooled"], first["wins"], first["ties"]), (1.5, 2, 2))
        self.assertAlmostEqual(first["makoto_first"], 2)
        self.assertAlmostEqual(first["rust_first"], 1)
        self.assertAlmostEqual(first["balanced"], 2**0.5)
        self.assertFalse(report["faster"])
        self.assertEqual(report["missed"], ["retail/1"])

    def test_paired_savings_and_nearest_rank(self):
        # Median of paired differences is distinct from difference of medians.
        scale = 1_000_000
        clock = timing.clock([x * scale for x in (1, 4, 5, 100)], [x * scale for x in (2, 9, 4, 104)])
        self.assertEqual((clock["makoto_ns_per_row"], clock["rust_ns_per_row"]), (4.5, 6.5))
        self.assertEqual(clock["saved_ns_per_row"], 2.5)
        values = [i * scale for i in range(20, 0, -1)]
        rank = timing.clock(values, [2 * x for x in values])
        self.assertEqual((rank["makoto_p95_ns_per_row"], rank["rust_p95_ns_per_row"]), (19, 38))

    def test_wrong_seed_mix_trial_or_order(self):
        for column, changed in ((0, "carry"), (1, self.rows[4][1]), (2, 2), (3, "RM")):
            rows = [row.copy() for row in self.rows]
            rows[0][column] = changed
            self.write(rows)
            with self.subTest(column=column), self.assertRaises(ValueError):
                timing.summarize(self.out, 4)

    def test_incomplete_or_extra(self):
        for n in (0, -4, 3, 4.0, True):
            with self.subTest(samples=n), self.assertRaisesRegex(ValueError, "complete cycles"):
                timing.validate_samples(n)
        for rows in (self.rows[:-1], self.rows[4:], self.rows + self.rows[:1]):
            self.write(rows)
            with self.subTest(rows=len(rows)), self.assertRaises(ValueError):
                timing.summarize(self.out, 4)
        self.write(self.rows, timing.TRIALS.replace("rust_cpu_ns", "rust_ns"))
        with self.assertRaisesRegex(ValueError, "timing header"):
            timing.summarize(self.out, 4)

    def test_repeated_clocks_under_new_seed(self):
        for i in range(4):
            self.rows[i + 4][4:] = self.rows[i][4:]
        with self.assertRaisesRegex(ValueError, "repeated timing stream"):
            self.read()

    def test_bad_wall_or_cpu_clock(self):
        for column in range(4, 8):
            for value in ("0", "01", "-1", "1.0", "", '"10"', str(1 << 53)):
                self.rows[0][column] = value
                with self.subTest(column=column, value=value), self.assertRaisesRegex(ValueError, "duration"):
                    self.read()
            self.rows[0][column] = 1

    def test_trial_row_framing(self):
        self.write(self.rows)
        path = self.out / "trials.csv"
        raw = path.read_bytes()
        for malformed in (raw[:-1], raw.replace(b"\n", b"\r\n"),
                          raw.replace(b",MR,", b",MR," + b"1" * 200, 1)):
            path.write_bytes(malformed)
            with self.assertRaisesRegex(ValueError, "trial line ending|oversized trial row"):
                timing.summarize(self.out, 4)

    def test_wrong_transcript(self):
        self.transcript.write_bytes(self.transcript.read_bytes().replace(b"16 batches", b"15 batches", 1))
        with self.assertRaisesRegex(ValueError, "run transcript"):
            self.read()

    def test_wrong_totals(self):
        self.prefixes.write_bytes(self.prefixes.read_bytes().replace(b",65535,0\n", b",65534,0\n", 1))
        with self.assertRaisesRegex(ValueError, "expected totals"):
            self.read()

    def test_oracle_slice_projection(self):
        # The independent generator visits the seeds in a different order.
        header, *rows = self.prefixes.read_text().splitlines()
        oracle = [header + ",part"]
        for group in reversed(range(15)):
            oracle.extend(row + ",whole" for row in rows[16 * group:16 * (group + 1)])
        oracle.append(rows[0] + ",prefix")
        self.assertEqual(timing.expected(oracle), self.prefixes.read_bytes())
        with self.assertRaisesRegex(ValueError, "slice count"):
            timing.expected(oracle[:-2])

    def test_offline_replay(self):
        # Isolate archive checks from Mach-O decoding. No compiler or executable is needed.
        self.write(self.rows)
        (self.root / "manifest.json").write_bytes(b"{}\n")
        (self.out / "measure").write_bytes(b"synthetic")
        (self.out / "kernel.o").write_bytes(b"object")
        fixture = replace(timing.mixes.ORIGINAL, obj=timing.digest(self.out / "kernel.o"))
        prepared = (b"body", {}, {"platform": "synthetic", "versions": {}})
        self.enterContext(patch.object(timing, "inputs", return_value=prepared))
        self.enterContext(patch.object(timing, "linked", return_value={"reference": "synthetic"}))
        info = timing.manifest(self.root, fixture, self.out, prepared, 4, "test", [[0, 0, 0]] * 2)
        path = self.out / "manifest.json"
        timing.mixes.write(path, info)
        report = timing.replay(self.root, fixture, self.out)
        self.assertEqual(report["reference"], timing.local_ref.DIFFERENCE)
        self.assertIn("15/15", timing.markdown(report))
        with self.assertRaisesRegex(ValueError, "manifest"):
            timing.replay(self.root, replace(fixture, reference=timing.local_ref.DELTA), self.out)
        for key, value in (("loads", [[0, -1, 0]] * 2), ("cpu", ""), ("format", True)):
            timing.mixes.write(path, {**info, key: value})
            with self.subTest(field=key), self.assertRaises(ValueError):
                timing.replay(self.root, fixture, self.out)
        timing.mixes.write(path, info)
        self.rows[0][4] += 1
        self.write(self.rows)
        with self.assertRaisesRegex(ValueError, "manifest"):
            timing.replay(self.root, fixture, self.out)


if __name__ == "__main__":
    unittest.main()
