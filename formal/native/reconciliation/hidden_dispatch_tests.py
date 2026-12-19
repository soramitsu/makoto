"""Projection checks for the pinned guard table and its Lean interpretation."""
from importlib.util import find_spec
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import hidden_dispatch as gates
    else:
        import hidden_dispatch as gates

# Optional checks use a locally produced Lean qualification directory.
PROOFS = os.environ.get("MAKOTO_TEST_RETAIL_LEAN")
LEAN = os.environ.get("MAKOTO_TEST_LEAN_BIN")


@unittest.skipUnless(AVAILABLE, "requires the external verification environment")
class Dispatch(unittest.TestCase):
    def setUp(self):
        self.rows = []
        for i in range(2815):
            mask = ((i+1) * 0x9e3779b1) & 0xffffffff
            self.rows.append((mask, (i*0x7f4a7c15) & mask, i))
        self.rows[2747:2750] = [None]*3
        self.selected = list(range(65))

    def test_roundtrip(self):
        indices, planes = gates.columns(self.rows)
        self.assertEqual(indices, [2747,2748,2749])
        self.assertEqual(len(planes), 32)
        for i, row in enumerate(self.rows):
            expected = row[:2] if row else (0,0)
            for j in (0,1):
                word = sum(((p[j] >> i) & 1) << k for k, p in enumerate(planes))
                self.assertEqual(word, expected[j])

    def test_bad_projection(self):
        for bad in (self.rows[:-1], self.rows+[None], self.rows[::-1],
                    [None]+self.rows[1:]):
            with self.assertRaises(ValueError):
                gates.columns(bad)
        for row in ((1,2,0), (1 << 32,0,0), (-1,0,0), (1,-1,0), (1,True,0)):
            with self.assertRaisesRegex(ValueError, "decoder test"):
                gates.columns([row]+self.rows[1:])
        for indices in (self.selected[:-1], self.selected[::-1], [1]*65,
                        self.selected[:-1]+[96909]):
            with self.assertRaisesRegex(ValueError, "edge indices"):
                gates.render(self.rows, indices)

    def test_binding(self):
        # Even a structurally valid replacement cannot change the pinned input.
        with patch.object(gates, "model", return_value=b""), \
                patch.object(gates, "rows", return_value=(self.rows,self.selected)):
            with self.assertRaisesRegex(ValueError, "different C dispatch projection"):
                gates.source(None, None)

    def test_encoding_targets(self):
        body = "".join(
            f"if ((z__{key} != zenc)) goto case_{i};\n"
            f"  z = zExecute{target}(zarg);\n  case_{i}: ;\n"
            for i,(key,target) in enumerate(
                (("A64","A64"), ("A32","A32"), ("T16","T16"), ("T32","T32__1"))))
        gates.mode_tests(body)
        for changed in (body.replace("z__A32", "z__A64"),
                        body.replace("zExecuteT16", "zExecuteA64"),
                        body.replace("case_0: ;", "case_4: ;"),
                        body.replace("!= zenc", "== zenc", 1)):
            with self.assertRaises(ValueError):
                gates.mode_tests(changed)

    @unittest.skipUnless(PROOFS and LEAN, "requires local Lean dependencies")
    def test_mutated_word(self):
        # A word satisfying the first excluded clause must reopen that bit.
        # First establish that the same check passes for the actual first fetch.
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            env = dict(os.environ, LEAN_PATH=os.pathsep.join((tmp,PROOFS)))
            for word, valid in (("0xd102c3ff", True), ("0xd503219f", False)):
                source = ("import HiddenDispatch\n"
                          "open NiuePay.HiddenDispatch\n"
                          "set_option maxRecDepth 32768\n"
                          "set_option maxHeartbeats 16000000\n"
                          f"example : (denied [(0,{word})]).testBit 0 = true := by decide +kernel\n")
                (path/"Probe.lean").write_text(source)
                result = subprocess.run([Path(LEAN)/"lean","-j1","-s65536",
                                         "-DwarningAsError=true","Probe.lean"],
                                        cwd=path, env=env, text=True, capture_output=True)
                log = result.stdout+result.stderr
                self.assertEqual(result.returncode, 0 if valid else 1, log)
                if not valid:
                    self.assertIn("Probe.lean:5:", log)
                    self.assertIn("decide", log)


if __name__ == "__main__":
    unittest.main()
