"""Exercise the compiler input checks with fresh ledgers and deliberately tiny C files."""
import json
import os
from pathlib import Path
import tempfile
import unittest

import compiler_execution as compiler

PRIOR = os.environ.get("MAKOTO_PRIOR")
EXPERIMENT = os.environ.get("MAKOTO_READS")


@unittest.skipUnless(PRIOR and EXPERIMENT, "set MAKOTO_PRIOR and MAKOTO_READS")
class BuildIdentity(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.code = self.folder/"arm-v9.4-a/c/armv9.c"
        self.code.parent.mkdir(parents=True)
        self.code.write_bytes(b"void test(void) {}\n")
        self.log = self.folder/"build.log"
        self.log.write_bytes(b"fixture\n")
        self.prior = Path(PRIOR)
        self.reads = Path(EXPERIMENT)
        self.old = json.loads((self.prior/"toolchain/inputs.json").read_bytes())
        self.reports = json.loads((self.reads/"report.json").read_bytes())["reports"]

    def prepare(self, profile):
        key = "stock-no-fold" if profile=="no-fold" else "fixed"
        flags = self.old["command"].copy()
        if profile=="no-fold":
            flags.remove("-Oconstant_fold")
        return {**self.old,"command":flags,"tools":self.reports[key]["tools"].copy()}

    def record(self, inputs):
        gen = compiler.gen
        raw = json.dumps(inputs).encode()
        (self.folder/"inputs.json").write_bytes(raw)
        meta = dict(inputs_sha256=gen.digest(raw),build_log_sha256=gen.file_sha(self.log),
                    output_bytes=self.code.stat().st_size,output_sha256=gen.file_sha(self.code))
        (self.folder/"generation.json").write_text(json.dumps(meta))

    def verify(self, profile):
        return compiler.certify(self.prior,self.folder,self.reads,profile)

    def test_profiles_and_flags(self):
        for profile,other in (("fixed","no-fold"),("no-fold","fixed")):
            inputs = self.prepare(profile)
            self.record(inputs)
            self.assertEqual(self.verify(profile),(self.code,compiler.gen.file_sha(self.code)))
            with self.assertRaises(ValueError):
                self.verify(other)
            inputs["command"].remove("-O")
            self.record(inputs)
            with self.assertRaises(ValueError):
                self.verify(profile)

    def test_unknown_profile(self):
        self.record(self.prepare("fixed"))
        with self.assertRaises(ValueError):
            self.verify("alternative")

    def test_wrong_toolchain(self):
        for profile in ("fixed","no-fold"):
            for key in self.old["tools"]:
                with self.subTest(profile=profile,key=key):
                    inputs = self.prepare(profile)
                    inputs["tools"][key] = "0"*64
                    self.record(inputs)
                    with self.assertRaises(ValueError):
                        self.verify(profile)

    def test_nonempty_cache(self):
        self.record({**self.prepare("fixed"),"empty_initial_cache":False})
        with self.assertRaises(ValueError):
            self.verify("fixed")

    def test_edited_inputs(self):
        for field in ("arm","release"):
            self.record({**self.prepare("fixed"),field:{}})
            with self.assertRaises(ValueError):
                self.verify("fixed")

    def test_changed_model_or_log(self):
        for file in [self.code,self.log,self.folder/"inputs.json"]:
            self.record(self.prepare("fixed"))
            file.write_bytes(file.read_bytes()+b" ")
            with self.assertRaises(ValueError):
                self.verify("fixed")


if __name__=="__main__":
    unittest.main()
