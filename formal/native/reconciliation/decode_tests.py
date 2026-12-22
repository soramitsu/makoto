"""Portable reader and kernel refusal checks, plus optional full bundle validation."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import condition_body, decode_bodies as audit, decode_export as export, decode_paths as paths
else:
    import condition_body
    import decode_bodies as audit
    import decode_export as export
    import decode_paths as paths


LEAN = os.environ.get("LEAN_BIN")
BUNDLE = os.environ.get("MAKOTO_TEST_CORRESPONDENCE")
ROUTINE = "execute_aarch64_instrs_branch_conditional_cond"
SAIL = f"""function decode_branch (c, n) = {{
  if c == 0b1111 then {{ assert(false) }};
  {ROUTINE}(c, SignExtend(n @ 0b00, 64))
}}"""
C = f"""unit zdecode_branch(uint64_t zc, uint64_t zn) {{
  unit result;
  if (zc == UINT64_C(15)) {{ return UNIT; }}
  RECREATE(lbits)(&zghz1);
  CONVERT_OF(lbits, fbits)(&zghz1, zn << 2, UINT64_C(21), true);
  RECREATE(lbits)(&zghz2);
  sign_extend(&zghz2, zghz1, INT64_C(64));
  result = z{ROUTINE}(zc, CONVERT_OF(fbits, lbits)(zghz2, true));
  return result;
}}"""
FIELDS = [(0, 4), (5, 19)]


class BodyTests(unittest.TestCase):
    def test_arguments(self):
        for n, expected in [(0, 0), (1, 4), (2**18, 2**64-2**20), (2**19-1, 2**64-4)]:
            for run in paths.compare(SAIL, C, FIELDS, [2, n]):
                self.assertEqual(run.output[0], ROUTINE)
                self.assertEqual([v.value for v in run.output[1]], [2, expected])

    def test_local_conversions(self):
        # A boolean selector would turn 2 into 1 before testing the flags.
        for ty in ("bool", "unit", "fbits"):
            body = condition_body.C_HEAD + "\n  " + ty + " zgaz33220;\n  return false;\n}"
            with self.subTest(ty=ty), self.assertRaisesRegex(ValueError, "declaration zgaz33220"):
                condition_body.Program(True).code(condition_body.c_steps(body))
        for ty, value in (("bool", "zn"), ("uint64_t", "(UINT64_MAX + 1)"),
                          ("int64_t", "UINT64_MAX")):
            changed = C.replace("unit result;", f"unit result; {ty} temp; temp = {value};")
            with self.subTest(ty=ty), self.assertRaisesRegex(ValueError, "write to temp"):
                paths.compare(SAIL, changed, FIELDS, [2, 2])

    def test_overlapping_specializations(self):
        a, b = paths.compare(SAIL, C, FIELDS, [2, 1])
        x, y = export.formula(a), export.formula(b)
        req = [(8, 0, 69, [2, 1], 2, [2, 4])]
        export.check_bindings({69: (2, [x], [y])}, req)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            export.check_bindings({69: (2, [x], [y, y])}, req)
        with self.assertRaisesRegex(ValueError, "shadowed"):
            export.check_bindings({69: (2, [((), 3, x[2]), x], [y])}, req)

    def test_malformed(self):
        for new in (C+" x", C.replace("zn << 2", "zn << 1"),
                    C.replace("21", "20"), C.replace("zn << 2", "zn << 64"),
                    C.replace("return result;", ""), C.replace("true", "false"),
                    C.replace("return result;", "return INT64_C(1);"),
                    C.replace("result = ", "goto unknown; result = "),
                    C.replace("result = ", "for_start_1: ; goto for_start_1; result = "),
                    C.replace("result = ", "outside = UNIT; result = "),
                    C.replace("return result;", "return bad;"),
                    C.replace("zghz2, true", "zghz3, true")):
            with self.subTest(body=new), self.assertRaises(ValueError):
                paths.compare(SAIL, new, FIELDS, [2, 2**18])
        with self.assertRaises(ValueError):
            paths.compare(SAIL, C, FIELDS, [15, 1])
        with self.assertRaises(ValueError):
            export.lean(("lit", "#eval 1"))

    def test_digest_first(self):
        with patch.object(audit.json, "loads", side_effect=AssertionError("parsed changed input")):
            for data in (b"{}", b"[]", b'{"BodyPlan":"#eval 0"}', b'{"../outside":"import Std"}'):
                with self.assertRaisesRegex(ValueError, "different body sources"):
                    audit.checked(data)
                with self.assertRaisesRegex(ValueError, "different effect proofs"):
                    audit.with_effects({}, data)

    def test_bad_files(self):
        with TemporaryDirectory() as tmp:
            name = Path(tmp)/"source"
            for kind in ("large", "symlink", "fifo"):
                if kind == "large":
                    with name.open("xb") as file:
                        file.truncate((1 << 20)+1)
                elif kind == "symlink":
                    name.symlink_to(__file__)
                else:
                    os.mkfifo(name)
                with self.assertRaises(ValueError):
                    audit.read(name, 1 << 20, "bad file")
                name.unlink()

    @unittest.skipUnless(LEAN, "requires LEAN_BIN")
    def test_kernel(self):
        pair = paths.compare(SAIL, C, FIELDS, [2, 1])
        files = {key: (audit.HERE/(key+".lean")).read_text()
                 for key in ("BodyPrimitives", "SailFields", "EffectLemmas", "EffectLogic", "ConditionCode")}
        files.update(export.render({69: (2, *[[export.formula(x)] for x in pair])}))
        src = """import BodyFunctions
open NiuePay.Body
example : source (69,[2,1]) = some (2,[2,4]) := by decide +kernel
example : generated (69,[2,524287]) = some (2,[2,18446744073709551612]) := by decide +kernel
example : source (69,[15,1]) = none := by decide +kernel
example : generated (69,[15,1]) = none := by decide +kernel
example : generated (69,[2]) = none := by decide +kernel
example : source (42,[2,1]) = none := by decide +kernel
"""
        files["BodyExample"] = src
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()/"proof"
            audit.trajectory.kernel.replay(files, root, Path(LEAN).resolve(), 2)
            for bad in ("source (69,[2,1]) = some (2,[2,8])",
                        "generated (69,[15,1]) = some (2,[15,4])",
                        "generated (69,[2,524287]) = some (2,[2,4])"):
                (root/"Changed.lean").write_text(
                    "import BodyFunctions\nopen NiuePay.Body\nexample : "+bad+" := by decide +kernel\n")
                proc = subprocess.run([Path(LEAN)/"lean", "-j1", "Changed.lean"], cwd=root,
                                      env=dict(os.environ, LEAN_PATH=str(root)),
                                      text=True, capture_output=True)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("Tactic `decide` proved that the proposition", proc.stdout+proc.stderr)

    @unittest.skipUnless(BUNDLE, "requires MAKOTO_TEST_CORRESPONDENCE")
    def test_full(self):
        folder = Path(BUNDLE)
        raw = (folder/"bodies.json").read_bytes()
        effect = (folder/"effects.json").read_bytes()
        base = audit.trajectory.with_handlers(audit.trajectory.checked((folder/"trajectory.json").read_bytes()))
        joined = audit.with_effects(audit.assemble(base, raw), effect)
        self.assertEqual(len(joined), 809)
        for src, marker in ((raw, b"def request"), (raw, b"def source69"),
                            (effect, b"theorem pair14"), (effect, b"def table35"),
                            (effect, b"theorem agreement"), (effect, b"theorem covered"),
                            (effect, b"theorem last")):
            with self.subTest(marker=marker), self.assertRaises(ValueError):
                index = src.index(marker)
                change = src[:index]+b"Z"+src[index+1:]
                if src is raw:
                    audit.checked(change)
                else:
                    audit.with_effects({}, change)
        with self.assertRaisesRegex(ValueError, "shadowed"):
            audit.assemble({"BodyPlan": ""}, raw)


if __name__ == "__main__":
    unittest.main()
