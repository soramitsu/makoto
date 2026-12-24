"""Portable checks for the two-emission comparison and proof readback."""
from copy import deepcopy
from pathlib import Path
import json
import os
import re
import unittest

if __package__:
    from . import regenerated_projection as proj, regenerated_replay as replay
else:
    import regenerated_projection as proj
    import regenerated_replay as replay

p, scan, tok = proj.program, proj.census, proj.tokens
EVIDENCE = os.environ.get("MAKOTO_TEST_REGENERATED")


class Recorder(unittest.TestCase):
    def test_single_writer(self):
        reader = proj.regenerated_recorder
        header = reader.HEADER.read_bytes()
        parsed = reader.recorder(header)
        self.assertIn("zBranchType_RET", parsed["body"])
        for extra in (b"observe_cut();", b"fputc(x, fd);", header):
            with self.assertRaises(ValueError):
                reader.recorder(header+extra)

    def test_bound_witness(self):
        reader = proj.regenerated_recorder
        row = dict(old=["a"], current=["b"], **reader.recorder(reader.HEADER.read_bytes()))
        row["body"].remove("<<")
        with self.assertRaises(ValueError):
            reader.witness(row)


class Census(unittest.TestCase):
    def test_identifier_family(self):
        a = b"unit zf(unit zgsz312) { zgsz312 = zfn(zghz34); goto cleanup_1; cleanup_1: ; }"
        b = b"unit zf(unit zgsz38){zgsz38=zfn(zghz35); goto cleanup_33; cleanup_33: ;}"
        self.assertEqual(len(scan.correspond(a, b)), 3)
        self.assertEqual(scan.compare(a, a), "identical")
        self.assertEqual(scan.compare(a, a+b" /*hi*/"), "lexical")
        self.assertEqual(scan.compare(a, b), "renumbered")
        for bad in [b.replace(b"zgsz38", b"zgaz38"), b.replace(b"zfn", b"zfm"),
                    b.replace(b"cleanup_33", b"cleanup_32", 1),
                    b.replace(b"goto", b"return"), b+b"()", b+b"#"]:
            self.assertEqual(scan.compare(a, bad), "other")

    def test_capture(self):
        a = b"zcbz31 = zcbz32; zcbz32 = zcbz31;"
        for other in (a.replace(b"zcbz31", b"zcbz32"), a.replace(b"zcbz32", b"zcbz33", 1)):
            self.assertEqual(scan.compare(a, other), "other")

    def test_literals(self):
        a = b'foo(1, "src/v8_base.sail:12.3-12.4", "zghz31");'
        for b in (a.replace(b"foo(1", b"foo(2"), a.replace(b"12.3", b"10.3"),
                  a.replace(b"zghz31", b"zghz32"), a+b" /*"):
            self.assertEqual(scan.compare(a, b), "other")

    def test_total_inventory(self):
        a = b"unit zf(unit a)\n{\n  return a;\n}\n"
        b = a.replace(b"zf", b"zg")
        c = a.replace(b"zf", b"zh")
        report = scan.inventory(a+b, c+a, {"sample": ["zf"]}, True)
        self.assertEqual(report["added"], ["zh"])
        self.assertEqual(report["removed"], ["zg"])
        self.assertEqual(report["totals"], {"identical": 1})
        for bad in (a+a, a[:-3], b):
            with self.assertRaises(ValueError):
                scan.inventory(a, bad, {"sample": ["zf"]})

    def test_signatures(self):
        head = proj.bp.SIGNATURES["AddrTop"][1]
        expected = head+"\n{\n  foo(zcbz3776);\n}"
        other = expected.replace("zcbz3776", "zcbz3801")
        self.assertEqual(proj.normalized("AddrTop", other), expected)
        for bad in (other.replace("bool", "unit"), other.replace("foo", "zcbz3776")):
            with self.assertRaises(ValueError):
                proj.normalized("AddrTop", bad)


@unittest.skipUnless(os.environ.get("MAKOTO_TEST_SAIL_C"), "provide the regenerated armv9.c")
class NewEmission(unittest.TestCase):
    def test_dispatch_storage(self):
        if __package__:
            from . import regenerated_handlers as reader
        else:
            import regenerated_handlers as reader
        raw = proj.pin.read(Path(os.environ["MAKOTO_TEST_SAIL_C"]), 512 << 20, proj.MODEL)
        spans = {k.encode(): (v.start,v.stop) for k,v in scan.index(raw).items()}
        tables = {key: [(tag,) for tag in range(n)] for key,n in reader.sc.GROUPS.items()}
        first, last = spans[b"z__DecodeA64_Reserved"]
        entries = reader.rb.SLOT.findall(raw[first:last])
        a, b = entries[0], entries[2]
        self.assertEqual(len(a),len(b))
        def refuse(code, expected):
            with self.assertRaisesRegex(ValueError,expected):
                reader.dispatch_slots(code,spans,tables,True)
        refuse(raw[:first]+raw[first:last].replace(a,b)+raw[last:], "aliased dispatch")
        for text in (b"  CREATE(sail_int)(&"+a+b");", b"  KILL(sail_int)(&"+b+b");"):
            self.assertEqual(raw.count(text),1)
            refuse(raw.replace(text,b" "*len(text)), "wrong lifetime")
        refuse(raw+b"\nvoid unexpected(void) { KILL(sail_int)(&"+a+b"); }\n", "nonlocal dispatch")

    def test_dispatch(self):
        if __package__:
            from . import sail_correspondence as sc
        else:
            import sail_correspondence as sc
        raw = proj.pin.read(Path(os.environ["MAKOTO_TEST_SAIL_C"]), 512 << 20, proj.MODEL)
        spans = scan.index(raw)
        for group, count in sc.GROUPS.items():
            original = raw[spans["z__DecodeA64_"+group]].decode()
            rows = list(sc.generated_cases(original, group, sail019=True))
            self.assertEqual(len(rows), count)
            with self.assertRaises(ValueError):
                list(sc.generated_cases(original, group))
            case = rows[0][1]
            finish = rows[0][2]
            for before, after in (("zmergez3var.ztup1 =", "zmergez3var.ztup0 ="),
                                  ("goto "+case+";", "goto "+finish+";"),
                                  ("zError_Undefined(", "zError_Unknown("),
                                  (finish+": ;", 'other(); '+finish+": ;")):
                changed = original.replace(before,after,1)
                self.assertNotEqual(original, changed)
                with self.assertRaises(ValueError):
                    entries = list(sc.generated_cases(changed, group, sail019=True))
                    # Checking the first row also verifies the actual
                    # comparison and the physical miss destination.
                    row, *flow = entries[0]
                    clause = re.search(r"&zSEE, INT64_C\((\d+)\)",row)
                    self.assertIsNotNone(clause)
                    tag = int(clause[1])
                    head = row.split("CONVERT_OF(sail_int, mach_int)(&zSEE,")[0]
                    sc.generated_guard(head,tag,flow[0])


class Programs(unittest.TestCase):
    def test_restricted_statements(self):
        head = "function BranchNotTaken (branchtype, branch_conditional) = {"
        def read(body):
            return list(p.program("BranchNotTaken", head+body+" }", False))
        self.assertEqual(read("return()"), [".done (.lit .unit)"])
        for body in ("do_work(); return()", "thing = true; return()", "_PC = unbound; return()"):
            with self.assertRaises(ValueError):
                read(body)

    def test_labels(self):
        self.assertEqual(tok.suffix("cleanup_0", "cleanup_"), 0)
        for label in ("cleanup_03","cleanup_","cleanup_-1","cleanup_2\\n","done_1","cleanup_10000000000"):
            with self.assertRaises(ValueError):
                tok.suffix(label, "cleanup_")

    def test_untrusted_text(self):
        for text in ("\\", "end\naxiom false", "z#eval", '"', "false\\x00", "#print"):
            with self.assertRaises(ValueError):
                tok.string_list([text])
            with self.assertRaises(ValueError):
                p.render([[text], [".done (.lit .unit)"]])

    def test_types(self):
        for x in ((True,64,False), (64,64,False), (5,65,False), (31,32,1)):
            with self.assertRaises(ValueError):
                tok.routes([x]*64)
        with self.assertRaises(ValueError):
            tok.declarations("old", ([],[]), ([],[]), [True]*10, True)


@unittest.skipUnless(EVIDENCE, "set MAKOTO_TEST_REGENERATED to the replay folder")
class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(EVIDENCE)
        cls.obs = json.loads(proj.pin.read(cls.root/"observations.json", 2 << 20, proj.REPORT))
        cls.reports = json.loads((cls.root/"reports.json").read_bytes())

    def test_reports(self):
        total = replay.verify(self.reports)
        self.assertEqual(total, json.loads((self.root/"summary.json").read_bytes())["conclusions"])
        for k in self.reports:
            edited = dict(self.reports)
            edited[k] = edited[k]+"unexpected axiom\n"
            with self.assertRaises(ValueError):
                replay.verify(edited)

    def test_emissions(self):
        src = p.witness(*self.obs["programs"])
        self.assertEqual(src, (self.root/"BranchCode.lean").read_text())
        obs = self.obs
        proof = tok.witness(obs["old"], obs["fresh"], obs["sail"], obs["generated"])
        self.assertEqual(proof, (self.root/"BranchObservations.lean").read_text())
        self.assertNotEqual(obs["old"][1], obs["fresh"][1])
        self.assertEqual(obs["sail"], obs["generated"])
        self.assertNotEqual(obs["sail"], obs["prior"])

    def test_wrapper(self):
        data = self.obs["address"]
        self.assertEqual(data["current"], data["output"])
        self.assertNotEqual(data["current"], data["snapshot"])
        fn = replay.translation_flow.witness
        self.assertEqual(fn(data), (self.root/"AddressInstances.lean").read_text())
        for op in ("publish\naxiom forged", "arbitrary", 1):
            altered = deepcopy(data)
            altered["current"][0][0] = op
            with self.assertRaises(ValueError):
                fn(altered)

    def test_context(self):
        report = json.loads((self.root/"observations.json").read_bytes())
        data = report["context"]
        self.assertEqual(data["sail"],data["generated"])
        self.assertEqual(len(data["controls"]),12)
        self.assertEqual(proj.translation_context.witness(data),
                         (self.root/"ContextTables.lean").read_text())
        data["generated"]["contexts"][0][0] = "changed.axiom"
        with self.assertRaises(ValueError):
            proj.translation_context.witness(data)

    def test_binding(self):
        for field in ("fresh", "generated", "programs", "sail", "definitions", "new_sha256"):
            alt = deepcopy(self.obs)
            del alt[field]
            self.assertNotEqual(proj.digest(proj.canonical(alt)), proj.REPORT)


if __name__ == "__main__":
    unittest.main()
