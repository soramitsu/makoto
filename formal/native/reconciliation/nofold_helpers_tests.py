"""Regression checks for the three additional primitives in the no-fold control."""
from pathlib import Path
import os
from tempfile import TemporaryDirectory
import unittest

import decode_paths as dp
import execute_bodies as eb
import nofold_helpers as nf
import regenerate_sail as gen
import regenerated_census as census


MODEL=os.environ.get("MAKOTO_NOFOLD_C")
PACKET=os.environ.get("MAKOTO_PRIOR")


class ReaderScope(unittest.TestCase):
    def test_unchanged_default(self):
        self.assertFalse(nf.enabled())
        decoder=object.__new__(dp.Run)
        decoder.c=True
        decoder.env={"UNIT":dp.nat(0),"other":dp.nat(1)}
        with self.assertRaises(ValueError):
            decoder.write_call("zZeros",[dp.nat(12)])
        with self.assertRaises(ValueError):
            decoder.call("zHaveFP16Ext",(("var","UNIT"),))

    def test_model_before_interpretation(self):
        with self.assertRaises(ValueError):
            with nf.control(None,b"unit main(void) {return UNIT;}"):
                self.fail("wrong model admitted")

    def test_invalid_runtime(self):
        with self.assertRaises(ValueError):
            nf.helpers(b"",b"",b"",b"")


@unittest.skipUnless(MODEL and PACKET,"set MAKOTO_NOFOLD_C and MAKOTO_PRIOR")
class Control(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code=gen.pin.read(Path(MODEL),512<<20,nf.MODEL)
        index=census.index(cls.code)
        with TemporaryDirectory() as tmp:
            lib=Path(tmp)/"library"
            gen.stage_library(Path(PACKET)/"inputs/releases/sail-0.19.tbz",lib)
            cls.helpers=[cls.code[index[name]] for name in ("zZeros","zHaveFP16Ext")]+[
                (lib/k).read_bytes() for k in ("sail.c","sail.h")]

    def test_changes(self):
        nf.helpers(*self.helpers)
        for i,before,after in (
            (0,b"zeros(",b"ones("),
            (0,b"goto end_function_",b"goto end_block_exception_"),
            (1,b" = true;",b" = false;"),
            (2,b"mpz_set_ui(*rop, (uint64_t) n);",b"mpz_set_ui(*rop, (uint64_t) n+1);"),
            (2,b"rop->len = mpz_get_ui(op);",b"rop->len = mpz_get_ui(op)+1;"),
            (3,b"#define UNIT 0",b"#define UNIT 1")):
            with self.subTest(change=after):
                parts=self.helpers.copy()
                self.assertIn(before,parts[i])
                parts[i]=parts[i].replace(before,after)
                with self.assertRaises(ValueError):
                    nf.helpers(*parts)

    def test_primitive_arguments(self):
        with nf.control(Path(PACKET),self.code):
            decoder=object.__new__(dp.Run)
            decoder.c=True
            decoder.env={"UNIT":dp.nat(0),"other":dp.nat(1)}
            self.assertEqual(decoder.write_call("zZeros",[dp.nat(12)]),dp.nat(0,12))
            self.assertEqual(decoder.call("zHaveFP16Ext",(("var","UNIT"),)),dp.nat(1))
            for x in (dp.nat(13),dp.Value(12,("var","x"),0)):
                with self.assertRaises(ValueError):
                    decoder.write_call("zZeros",[x])
            with self.assertRaises(ValueError):
                decoder.call("zHaveFP16Ext",(("var","other"),))
            execution=object.__new__(eb.Execution)
            execution.c=True
            env={}
            execution.assign=lambda k,x:env.update({k:x})
            self.assertEqual(execution.call("undefined_int",(("ref","dst"),("var","UNIT"))),0)
            self.assertEqual(env,{"dst":0})
            for args in ((("ref","dst"),),(("var","UNIT"),),(("ref","dst"),("var","other"))):
                with self.assertRaises(ValueError):
                    execution.call("undefined_int",args)
        self.assertFalse(nf.enabled())

    def test_scope_unwound(self):
        with self.assertRaises(RuntimeError):
            with nf.control(Path(PACKET),self.code):
                self.assertTrue(nf.enabled())
                raise RuntimeError()
        self.assertFalse(nf.enabled())


if __name__=="__main__":
    unittest.main()
