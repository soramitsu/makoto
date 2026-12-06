"""Regression checks for the prevalidated-string timing report."""

import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from benchmark_result import check, sweep_cases

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "examples/norito/benchmark"))
import rust_reference


class TimingReport(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.binary = Path(temp.name) / "benchmark"
        self.binary.write_bytes(b"timing report test")
        self.log = Path(temp.name) / "timings"
        digest = hashlib.sha256(self.binary.read_bytes()).hexdigest()
        self.lines = [f"Benchmark executable SHA-256 {digest}", "3 alternating samples, 1 MiB"]
        for label, size in sorted(sweep_cases("short")):
            self.lines.append(f"encode prevalidated on both sides: {label}, {41+size} wire bytes")
            for clock in ("elapsed", "thread"):
                self.lines.append(f"{size} {1024**2//max(1,size)} {clock} 10 20 n/a n/a 0.50 3/3 +10 100")

    def report(self, **options):
        self.log.write_text("\n".join(self.lines))
        return check(self.binary, self.log, "short", **options)

    def test_empty_input_still_measures_the_advertised_iteration_count(self):
        self.assertEqual(self.report()["case_process_medians_faster_on_both_clocks"], 18)
        index = next(i for i, text in enumerate(self.lines) if text.startswith("0 1048576 elapsed"))
        self.lines[index] = self.lines[index].replace("1048576", "1")
        with self.assertRaisesRegex(ValueError, "iteration count"):
            self.report()

    def test_strict_gate_and_complete_measurements_share_the_same_outcomes(self):
        row = next(i for i, text in enumerate(self.lines) if " elapsed " in text)
        self.lines[row] = self.lines[row].replace("10 20 n/a", "20 20 n/a")
        with self.assertRaisesRegex(ValueError, "did not win"):
            self.report()
        result = self.report(require_all_faster=False)
        self.assertEqual(result["case_process_medians_faster_on_both_clocks"], 17)
        self.assertEqual(result["case_process_medians_faster_by_clock"], {"thread": 18, "elapsed": 17})
        self.assertEqual(len(result["medians_tied_or_faster_in_rust"]), 1)
        self.assertEqual(result["elapsed_speedup_range"], [1, 2])

    def test_cross_process_summary_preserves_every_elapsed_loss(self):
        first = next(i for i, row in enumerate(self.lines) if " elapsed " in row)
        original = self.lines[:]
        self.lines = original[:1]
        for i in range(1, 4):
            rows = original[1:]
            if i == 1:
                rows[first-1] = rows[first-1].replace("10 20 n/a", "40 20 n/a")
            self.lines += [f"Benchmark process {i} of 3", *rows]
        result = self.report(require_all_faster=False)
        self.assertEqual(result["cases_faster_by_median_process_speedup"], {"thread":18, "elapsed":18})
        self.assertEqual(result["elapsed_speedup_range"], [2, 2])
        self.assertEqual(result["case_process_medians_faster_by_clock"], {"thread":54, "elapsed":53})
        self.assertEqual(result["medians_tied_or_faster_in_rust"][0]["process"], 1)

    def test_clocks_must_describe_the_same_timed_output(self):
        index = next(i for i, text in enumerate(self.lines) if " thread " in text)
        self.lines[index] = self.lines[index].removesuffix("100") + "99"
        with self.assertRaisesRegex(ValueError, "output checksum"):
            self.report()


class RustReference(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.source = self.root / "crates/norito/src/lib.rs"
        self.source.parent.mkdir(parents=True)
        self.source.write_text("pub const FLAG: u8 = 2;")
        self.archive = self.root / "libnorito.rlib"
        self.archive.write_bytes(b"!<arch>\nreference")
        self.log = self.root / "build.log"
        revision = "1" * 40
        identity = patch.object(rust_reference, "checkout_id", return_value=revision)
        identity.start()
        self.addCleanup(identity.stop)
        self.log.write_text(
            f"Iroha {revision}; crates/norito source SHA-256 {rust_reference.rust_sources(self.root)}\n"
            f"Rust Norito rlib SHA-256 {hashlib.sha256(self.archive.read_bytes()).hexdigest()}\n"
            "rustc 1.99.1 (example 2026-12-01)\n"
        )

    def check(self):
        return rust_reference.check_reference(self.log, self.root, self.archive)

    def test_same_revision_with_changed_crate_source(self):
        self.assertEqual(self.check()["iroha_revision"], "1" * 40)
        self.source.write_text("pub const FLAG: u8 = 1;")
        with self.assertRaisesRegex(ValueError, "sources differ"):
            self.check()

    def test_replaced_compiled_library(self):
        self.archive.write_bytes(b"!<arch>\ndifferent")
        with self.assertRaisesRegex(ValueError, "rlib differs"):
            self.check()

    def test_source_changed_during_recorded_build(self):
        with self.log.open("a") as log:
            log.write("Rust crate sources changed during the build\n")
        with self.assertRaisesRegex(ValueError, "changed during"):
            self.check()


if __name__ == "__main__":
    unittest.main()
