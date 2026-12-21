"""CPU-only source and native-profile checks using a synthetic Metal listing."""
from copy import deepcopy
from hashlib import sha256
import unittest

if __package__:
    from . import whole_repair as wr, test_whole_pgo as fixture
else:
    import whole_repair as wr
    import test_whole_pgo as fixture


LISTING = """0: 20 threadgroup_store i16, xy, r1l_r1h, r0h, 0
1: 21 extr r1, r2, r3, 16
2: 22 extr r2, r3, r2, 16
3: 23 threadgroup_load i16, xy, r2l_r2h, r0h, 0
4: 24 stop"""
SOURCE, LAUNCH = fixture.SOURCE, fixture.LAUNCH


def parent():
    plan=dict(changes=[[*fixture.base.SHORT[0],"high"]],ceiling="max160")
    row=fixture.record("parent")
    row.update(main=sha256(bytes(range(32,37))).hexdigest(),main_offset=12,text_bytes=17,
               source=sha256(wr.emit(SOURCE,*LAUNCH,plan).encode()).hexdigest())
    row["pipeline"]["threadgroup_bytes"]=0
    row["analysis"]=dict(sites=[[0,"threadgroup_store",0,4],[3,"threadgroup_load",0,4]],
                         traffic_bytes=dict(threadgroup_store=4,threadgroup_load=4),
                         instructions=5,ops=dict(threadgroup_store=1,threadgroup_load=1,extr=2,stop=1))
    return plan,row


class Repair(unittest.TestCase):
    def test_single_spill_controls(self):
        plan,row=parent()
        original=deepcopy(plan)
        self.assertEqual(wr.locate(LISTING,row),(16,0))
        variants=list(wr.variants(SOURCE,*LAUNCH,plan,row,LISTING))
        self.assertEqual([k for k,_,_ in variants],["low","high","split"])
        self.assertEqual(len({unit for _,_,unit in variants}),3)
        self.assertEqual(plan,original)
        for mode,edits,text in variants:
            self.assertEqual(edits["extracts"][0][:2],[16,mode])
            self.assertEqual(edits["extracts"][0][3],0)
            self.assertEqual(wr.emit(SOURCE,*LAUNCH,edits),text)
            self.assertIn("max_total_threads_per_threadgroup(160)",text)

    def test_untrusted_measurement(self):
        for field,bad in (("source","stale"),("main","other"),("entry","new"),("text_bytes",66)):
            plan,row=parent()
            with self.subTest(field=field), self.assertRaises(ValueError):
                list(wr.variants(SOURCE,*LAUNCH,plan,dict(row,**{field:bad}),LISTING))
        for field,bad in (("sites",[]),("ops",{}),("traffic_bytes",{}),("instructions",6)):
            plan,row=parent()
            row["analysis"][field]=bad
            with self.subTest(field=field), self.assertRaises(ValueError):
                wr.locate(LISTING,row)
        plan,row=parent()
        row["pipeline"]["threadgroup_bytes"]=4
        with self.assertRaises(ValueError):
            wr.locate(LISTING,row)

    def test_bad_listing(self):
        _,row=parent()
        for bad in (LISTING.replace("2:","3:"), LISTING.replace("21 extr","2a extr"),
                    LISTING.replace("r2, 16","r2, 24"),LISTING.replace("3: 23","8: 23")):
            with self.assertRaises(ValueError):
                wr.locate(bad,row)


if __name__=="__main__":
    unittest.main()
