"""Regression controls for the seeded retail proof and its recorded PCs."""
from hashlib import sha256
from importlib.util import find_spec
import json
import os
from pathlib import Path
from struct import pack
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import vector_schedule as pc
else:
    import vector_schedule as pc

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import retail_seed_audit as seed
    else:
        import retail_seed_audit as seed

# Supply only locally built Lean modules. No proof binary is loaded from
# either recorded machine run.
PROOFS = os.environ.get("MAKOTO_TEST_RETAIL_LEAN")
LEAN = os.environ.get("MAKOTO_TEST_LEAN_BIN")
SEGMENTS = os.environ.get("MAKOTO_SAIL_SEGMENTS")
ROOT = Path(__file__).resolve().parents[3]/"target/services-02"


@unittest.skipUnless(AVAILABLE, "requires the external verification environment")
class SeedInputs(unittest.TestCase):
    def test_archive_args(self):
        common = ["--evidence", "inputs", "--lean-bin", "lean", "--output", "result", "--jobs", "3"]
        files = ["--snapshot", "model", "--sail-source", "decoder", "--archive", "observations"]
        with patch.object(seed, "qualify") as qualify:
            seed.main(common + files)
            qualify.assert_called_once_with(evidence=Path("inputs"), lean_bin=Path("lean"),
                                            output=Path("result"), jobs=3, snapshot=Path("model"),
                                            sail_source=Path("decoder"), archive=Path("observations"))
        for missing in (0, 2, 4):
            with self.subTest(missing=files[missing]), self.assertRaisesRegex(ValueError, "together"):
                seed.main(common + files[:missing] + files[missing+2:])

    def test_each_column(self):
        row = (bytes([1]), pack("<Q", 10), pack("<Q", 10), bytes(8),
               pack("<Q", 1), pack("<Q", 1), pack("<Q", 10), bytes([11]))

        def endpoints(columns):
            return json.loads(seed.run_checker("reconciliation/seed_chunks", ["prefix"], columns))

        initial, first = map(tuple, endpoints(row))
        self.assertEqual(initial, (0x0123456789abcdef, 0, 0, 0, 0, 0, 0, 0))
        self.assertEqual(first, (5349038068458057920, 0, 0, 0, 0, 1, 1, 10))
        for i, value in enumerate(row):
            with self.subTest(column=i):
                changed = list(row)
                changed[i] = value[:-1]+bytes([value[-1] ^ 1])
                with self.assertRaisesRegex(ValueError, "different seeded column bytes"):
                    endpoints(changed)

    def test_seed_modules(self):
        # Digest of the original state table, 16 batches and certificate.
        ends, batches, certificate = seed.seed_inputs(pc.columns_for_seed())
        self.assertEqual(ends[-1], [0xff8d2e91565dc952, *pc.EXPECTED])
        self.assertEqual(list(batches), [f"RetailChunk{i:02d}" for i in range(16)])
        table = json.dumps(ends, separators=(",", ":")).encode()
        code = b"\0".join((table, *batches.values(), certificate))
        self.assertEqual(sha256(code).hexdigest(),
                         "ec87aeee718e18a5418a861f9e126703b547b477e0d149909566806a213f78a0")

    def test_changed_driver(self):
        with TemporaryDirectory() as tmp:
            chain = Path(tmp)/"niuepay-vector/chain"
            chain.mkdir(parents=True)
            (chain/"main.rs").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "changed retail driver"):
                seed.prepare(Path(tmp))


@unittest.skipUnless(PROOFS and LEAN, "requires local Lean dependencies")
class SeedKernel(unittest.TestCase):
    def test_first_waiver(self):
        # The first partial waiver consumes an extra draw. Require both
        # altered claims to fail specifically at kernel reduction.
        cursor, credit = 5597491758182410618, 620
        cases = (("Original", cursor, credit), ("WrongCursor", cursor+1, credit),
                 ("WrongCredit", cursor, credit+1))
        tools = Path(LEAN).resolve()
        with TemporaryDirectory() as tmp:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join((tmp, str(Path(PROOFS).resolve()))),
                       PATH=str(tools)+os.pathsep+os.environ["PATH"])
            for name, state, paid in cases:
                with self.subTest(module=name):
                    source = f"""import RetailDraw
open NiuePay.RetailDraw
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
theorem checkpoint : Span 49 initial ⟨{state},7,2400,2366,34,42,82,{paid}⟩ := by
  apply verify
  decide +kernel
#print axioms checkpoint
"""
                    (Path(tmp)/(name+".lean")).write_text(source, encoding="utf-8")
                    result = subprocess.run([tools/"lean", "-j1", "-s65536", "-DwarningAsError=true",
                                             "-o", name+".olean", name+".lean"],
                                            env=env, cwd=tmp, capture_output=True, text=True)
                    log = result.stdout + result.stderr
                    if name == "Original":
                        self.assertEqual(result.returncode, 0, log)
                        self.assertEqual(log.strip(), "'checkpoint' depends on axioms: [propext, Quot.sound]")
                        subprocess.run([tools/"leanchecker", name], env=env, cwd=tmp, check=True)
                    else:
                        self.assertEqual(result.returncode, 1, log)
                        self.assertIn("proved that the proposition", log)
                        self.assertIn("is false", log)


@unittest.skipUnless(SEGMENTS, "set MAKOTO_SAIL_SEGMENTS to the recorded segment directory")
class RecordedPCs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archive = Path(SEGMENTS)
        cls.image, cls.rebuild = (pc.read_regular(ROOT/variant/"chain/measure", 1 << 20, "missing image")
                                  for variant in ("niuepay-vector", "niuepay-vector-rebuild"))

    def test_both_links(self):
        sources, report = pc.trace_inputs(self.image, self.archive)
        other, rebuilt = pc.trace_inputs(self.rebuild, self.archive)
        self.assertEqual(sources, other)
        self.assertEqual(report["pages_sha256"], rebuilt["pages_sha256"])
        self.assertEqual(len(report["pages_sha256"]), 5)
        self.assertEqual(sum(n for _, n in report["ranges"]), 971)
        self.assertEqual(len(report["durations"]), 33)
        self.assertEqual(sum(report["durations"]), 20_069_979)
        self.assertEqual(sha256(sources["RetailTraceData"]).hexdigest(),
                         "cb083f09e11d8adb1e0cb72ca048af9e40b976f70be7df372641b2cf28a3a5f6")

    def test_wrong_image(self):
        with self.assertRaisesRegex(ValueError, "wrong retail image"):
            pc.trace_inputs(self.image[:-1], self.archive)

    def reject(self, index, replacement, message):
        # Substitute only the specified read. The archive remains immutable.
        target = self.archive/str(index)/"pc.bin"
        read = pc.read_regular

        def altered(path, *args):
            return replacement if path == target else read(path, *args)

        with patch.object(pc, "read_regular", altered), self.assertRaisesRegex(ValueError, message):
            pc.trace_inputs(self.image, self.archive)

    def test_truncated_offset(self):
        raw = pc.read_regular(self.archive/"0/pc.bin", 8_000_000, "missing first PC")
        self.reject(0, raw[:-1], "PC expansion mismatch at segment 0")

    def test_changed_offset(self):
        raw = pc.read_regular(self.archive/"0/pc.bin", 8_000_000, "missing first PC")
        self.reject(0, bytes([raw[0] ^ 4])+raw[1:], "PC expansion mismatch at segment 0")

    def test_missing_scalar(self):
        self.reject(1, b"", "missing scalar PC")

    def test_reordered_scalar_rows(self):
        # Exchange one payment with one charge. The mutated stream still
        # decodes to a legal program with exactly the same byte count.
        raw = pc.read_regular(self.archive/"1/pc.bin", 8_000_000, "missing batch trace")
        # Derive the two paths from the independent seeded scheduler.
        kinds = bytearray(pc.columns_for_seed()[0][65280:65535])
        self.assertEqual(pc.batch_trace(65535, kinds), raw)
        payment, charge = kinds.index(1), kinds.index(0)
        kinds[payment], kinds[charge] = 0, 1
        changed = pc.batch_trace(65535, kinds)
        self.assertEqual(len(changed), len(raw))
        self.assertNotEqual(changed, raw)
        self.reject(1, changed, "wrong retail trace")


if __name__ == "__main__":
    unittest.main()
