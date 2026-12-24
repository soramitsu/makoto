"""Refuse altered reset, exception and wrapper observations."""
import copy
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import dispatch_pending as probe


class StopPoint(unittest.TestCase):
    def test_one_edit(self):
        source=b"prefix"+probe.SITE+probe.COPY+b"suffix"
        marked=probe.marked(source)
        self.assertEqual(marked.count(probe.TRAP),1)
        self.assertEqual(marked.replace(probe.TRAP,b""),source)
        self.assertIn(b"have_exception = true;"+probe.TRAP+b"\n  post_exception_handlers_",marked)

    def test_missing_or_ambiguous(self):
        span=probe.SITE+probe.COPY
        for raw in (b"",span+span,span.replace(b"true",b"false"),probe.SITE,
                    span.replace(b"zgsz3250207",b"UNIT")):
            with self.assertRaises(ValueError):
                probe.marked(raw)


DIR=os.environ.get("MAKOTO_PENDING")
ORIGINAL=os.environ.get("MAKOTO_REFERENCE")
PRIOR=os.environ.get("MAKOTO_PRIOR")


@unittest.skipUnless(DIR and ORIGINAL and PRIOR,"set MAKOTO_PENDING, MAKOTO_REFERENCE and MAKOTO_PRIOR")
class FaultTrace(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases=probe.inputs(Path(PRIOR))
        cls.original=json.loads((Path(ORIGINAL)/"original.json").read_bytes())
        cls.inputs=json.loads((Path(DIR)/"traces.json").read_bytes())
        cls.outputs=json.loads((Path(DIR)/"exits.json").read_bytes())

    def setUp(self):
        scratch=TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root=Path(scratch.name)
        self.old=copy.deepcopy(self.inputs)
        self.new=self.outputs.copy()

    def assess(self):
        for file,values in [("traces",self.old),("exits",self.new)]:
            (self.root/(file+".json")).write_text(json.dumps(values))
        return probe.compare(self.root,self.root,self.cases,self.original)

    def test_unchanged(self):
        self.assertEqual(self.assess(),23)
        self.assertEqual(probe.cases_module(self.cases).count("theorem fault"),23)

    def test_missing_observation(self):
        for data in (self.old,self.new):
            key=next(iter(data))
            saved=data.pop(key)
            with self.assertRaises(ValueError):
                self.assess()
            data[key]=saved

    def test_halfword_order(self):
        key=next(k for k in self.old if k.startswith("T32-"))
        self.old[key]["ram"][2:]=reversed(self.old[key]["ram"][2:])
        with self.assertRaises(ValueError):
            self.assess()

    def test_rewrite_history_on_both_sides(self):
        key=next(iter(self.old))
        self.old[key]["stdout"]="9"+self.old[key]["stdout"]
        self.new[key]="9"+self.new[key]
        with self.assertRaises(ValueError):
            self.assess()

    def test_different_stop(self):
        key=next(iter(self.old))
        for field in ("unmatched","constrained","4096","3772"):
            raw=self.inputs[key]["stdout"]
            lines=raw.splitlines(True)
            lines[-1]=lines[-1].replace(field,"changed")
            self.assertNotEqual(raw,"".join(lines))
            self.old[key]["stdout"]="".join(lines)
            with self.assertRaises(ValueError):
                self.assess()

    def test_corrupt_exit(self):
        key=next(iter(self.new))
        for field in ("exception","pc","opcode","enc","see"):
            lines=self.outputs[key].splitlines(True)
            row=lines[-2].split()
            i=probe.reset.FIELDS.index(field)
            row[i]=str(int(row[i])+1)
            lines[-2]=" ".join(row)+"\n"
            self.new[key]="".join(lines)
            with self.assertRaises(ValueError):
                self.assess()


if __name__=="__main__":
    unittest.main()
