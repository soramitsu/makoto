"""Synthetic CPU-only checks of extract plan combinations and launch binding."""
from hashlib import sha256
import unittest

if __package__:
    from . import extract_pgo as pgo, test_paired_extract as fixture
else:
    import extract_pgo as pgo
    import test_paired_extract as fixture

native = fixture.native
TARGET = native.ENTRY, native.GPU, native.WIDTH
SOURCE = fixture.mixed() + """
kernel void mk_map(uint i [[thread_position_in_grid]]) {
    if (i >= 256u) return;
}
"""


class ExtractProfile(unittest.TestCase):
    def test_edits_on_original_indices(self):
        body = fixture.pe.lower(SOURCE, carry="left")
        edits = [(8,"low",1,0), (16,"high",1,0)]
        text,count = pgo.extract_mix.lower(body,edits)
        self.assertGreater(count,1)
        self.assertEqual((text,count),pgo.extract_mix.lower(body,reversed(edits)))
        for bad in (edits*2, [(15,"high",1,0)]):
            with self.assertRaises(ValueError):
                pgo.extract_mix.lower(body,bad)

    def test_profile_binds_launch(self):
        spec = dict(schedule="left_all",exact=True,edits=[[8,"low",1,0]],ceiling="max128")
        text = dict(pgo.variants(SOURCE,*TARGET,256,{"v":spec},exact_dispatch=True))["v"]
        self.assertNotIn("if (i",text)
        self.assertIn("max_total_threads_per_threadgroup(128)",text)
        row = fixture.record("v")
        row["source"] = sha256(text.encode()).hexdigest()
        binding = pgo.bind(SOURCE,*TARGET,256,spec,row,exact_dispatch=True)
        self.assertEqual(pgo.apply(SOURCE,binding,*TARGET,256,exact_dispatch=True),text)
        with self.assertRaises(ValueError):
            pgo.apply(SOURCE,binding,*TARGET,256)
        for field,value in (("grid",128),("width",64),("entry","x"),("device",{}),
                            ("input_source","missing"),("source","stale")):
            with self.subTest(field=field), self.assertRaises(ValueError):
                pgo.apply(SOURCE,{**binding,field:value},*TARGET,256,exact_dispatch=True)
        row["analysis"]["sites"] = [1]
        with self.assertRaises(ValueError):
            pgo.bind(SOURCE,*TARGET,256,spec,row,exact_dispatch=True)

    def test_fail_closed(self):
        for plan in (dict(schedule="missing"), dict(schedule="default",vector=True),
                     dict(schedule="default",ceiling="max1"), dict(schedule="default",exact=1),
                     dict(schedule="left_all",unknown=True)):
            with self.assertRaises(ValueError):
                dict(pgo.variants(SOURCE,*TARGET,256,{"test":plan}))

    def test_timing_budget_and_diagnostic(self):
        records = {k:fixture.record(k) for k in ("default","spill","wide","short","other","bad")}
        records["spill"]["analysis"]["sites"] = [1]
        records["wide"]["analysis"]["highest_general_register"] = 40
        records["bad"].pop("live")
        records["short"]["live"]["native"]["peak_halfwords"] = 74
        names,reasons = pgo.shortlist(records,*TARGET,limit=2,register_words=40,controls=["spill"])
        self.assertEqual(names,["default","spill","other","short"])
        self.assertEqual(reasons,dict(spill="local memory",wide="timing budget",bad="unknown liveness"))
        subset = {k:records[k] for k in names}
        times = native.sweeps(names,{"spill":[1]*8,"short":[2]*8,"other":[3]*8})
        profile = pgo.residency.select(subset,times,*TARGET,controls=["spill"])
        self.assertEqual(profile["winner"],"short")
        self.assertEqual(pgo.finalist(subset,profile,register_words=40,controls=["spill"]),"other")


if __name__=="__main__":
    unittest.main()
