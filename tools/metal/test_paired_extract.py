"""CPU-only checks of Metal funnel lowering, carry selection and profile replay."""
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import funnel_schedule as funnel, paired_extract as pe, schedule_pgo as pgo
    from . import test_residency as native, test_value_schedule as example, value_schedule as vs
else:
    import funnel_schedule as funnel
    import paired_extract as pe
    import schedule_pgo as pgo
    import test_residency as native
    import test_value_schedule as example
    import value_schedule as vs


def scalar(n):
    return f"        const uint mk_value2 = (mk_value0 >> {n}) | (mk_value1 << {32-n});\n"


def mixed():
    """Two helper shift amounts plus a separate rotation in the entry."""
    source = example.module().replace("    v0[v2] = v8;", """    v8 = as_type<ulong>((as_type<uint2>(v8) >> 8) | (as_type<uint2>(v8).yx << 24));
    v0[v2] = v8;""")
    return source.replace("    v10[0] = a;", """    ulong v12;
    ulong v13;
    v12 = a;
    v13 = as_type<ulong>((as_type<uint2>(v12) >> 1) | (as_type<uint2>(v12).yx << 31));
    v10[0] = v13;""")


class Funnel(unittest.TestCase):
    def test_join_matches_unsigned_word_shifts(self):
        word = example.WORD
        for n in range(1, 32):
            text, count = funnel.lower(scalar(n), "join", shifts=iter([n]))
            self.assertEqual(count, 1)
            match = re.fullmatch(r"        const uint mk_value2 = uint\(as_type<ulong>\("
                                 r"uint2\(mk_value([01]), mk_value([01])\)\) >> (\d+)\);\n", text)
            self.assertIsNotNone(match)
            lo, hi, amount = map(int, match.groups())
            for x, y in ((0, 0), (word, 0), (0, word), (word, word), (1 << 31, 1),
                         (0x89abcdef, 0x01234567), (1 << n, 1 << (n-1))):
                parts = x, y
                wide = parts[lo] | (parts[hi] << 32)
                self.assertEqual((wide >> amount) & word, (x >> n) | ((y << (32-n)) & word))
            self.assertEqual(funnel.lower(text, "join", shifts=[n]), (text, 0))

    def test_policy_and_shift_filter(self):
        source = scalar(1) + scalar(8) + scalar(16) + scalar(24)
        for policy in funnel.POLICIES:
            text, count = funnel.lower(source, policy, shifts=(1, 8, 24))
            self.assertEqual(count, 2 if policy == "bytes" else 3)
            self.assertIn(scalar(16), text)
            self.assertEqual(scalar(1) in text, policy == "bytes")
            if policy == "bytes":
                self.assertIn("(mk_value0).yzw, as_type<uchar4>(mk_value1).x)", text)
                self.assertIn("(mk_value0).w, as_type<uchar4>(mk_value1).xyz)", text)
        for shifts in ([], [0], [1.0], [True], [32], [-1, 4]):
            with self.assertRaises(ValueError):
                funnel.lower(source, "join", shifts=shifts)
        with self.assertRaises(ValueError):
            funnel.lower(source, "unknown", shifts=[8])
        for bad in ("uint", "mk_value1", "<< 24", "const "):
            text = scalar(8).replace(bad, "unknown")
            self.assertEqual(funnel.lower(text, "join", shifts=[8]), (text, 0))

    def test_vector_keeps_both_orders_and_scope(self):
        swapped = "as_type<ulong>(as_type<uint2>(v7).yx)"
        for n in (1, 16, 31, 33, 48, 63):
            source = example.module(n)
            text, count = pe.vector(source)
            self.assertEqual(count, 2)
            a, b = ("v7", swapped) if n < 32 else (swapped, "v7")
            self.assertEqual(text.count(f"uint2(uint({a} >> {n%32}), uint({b} >> {n%32}))"), 2)
            self.assertEqual(pe.vector(text), (text, 0))
            self.assertEqual(pe.lower(source), text)
        batch = source.replace("mk_device_7", "mk_batch2_7").replace("v7", "l1_v7")
        self.assertEqual(pe.vector(source + batch)[1], 4)
        for bad in (source.replace("ulong v7;", "uint v7;"),
                    source.replace("ulong v8;", "uint v8;"),
                    source.replace("<< 1", "<< 2"),
                    source.replace(".yx >>", " >>"),
                    source.replace("(v7) <<", "(v6) <<"),
                    source.replace("mk_device_7", "foreign"), example.module(32)):
            self.assertEqual(pe.vector(bad), (bad, 0))
            with self.assertRaises(vs.Unsupported):
                pe.lower(bad)
        with self.assertRaises(vs.Unsupported):
            pe.lower(example.module(32), carry="left")
        for prologue in (False, 1):
            with self.assertRaises(ValueError):
                pe.lower(source, prologue=prologue)


class Carries(unittest.TestCase):
    def test_folded_and_reused_operands_preserve_full_width_arithmetic(self):
        source = example.module(17)
        for fold in (None, "left", "right"):
            for carry in ("reuse", "short", "early"):
                text = vs.lower(source, carry=carry, fold=fold, expand=False)
                body = text.split("++mk_element) {\n")[1].split("    }\n")[0]
                for a, b in ((0, 0), (1, example.WORD), (example.MASK, 1),
                             (example.MASK, example.MASK), (0xffffffffffff0000, 0x1ffff)):
                    self.assertEqual(example.run_lane(body, a, b), example.reference(a, b, 17))
        for bad in ("both", 0, True):
            with self.assertRaises(ValueError):
                vs.lower(source, fold=bad)

    def test_carry_choice_tracks_last_use_and_output_roots(self):
        for fold in ("left", "right"):
            graph = vs.Graph("reuse", False, fold)
            a, b = [(graph.op(name+"x"), graph.op(name+"y")) for name in "ab"]
            lo, hi = graph.apply("+", a, b)
            partial, other = graph.nodes[hi].inputs
            first, bit = graph.nodes[partial].inputs
            self.assertEqual((first, other), (a[1], b[1]) if fold == "left" else (b[1], a[1]))
            graph.op("later", b[0])
            for roots, longer, shorter in (({hi}, b, a), ({hi, a[0]}, a, b)):
                for reverse, expected in ((False, longer), (True, shorter)):
                    vs._reuse(graph.nodes, roots, reverse=reverse)
                    self.assertEqual(graph.nodes[bit].inputs, (lo, expected[0]))


def record(name, peak=72, high=0, size=3):
    item = native.record(name)
    item["analysis"].update(instructions=size, ops={"add": size-1, "stop": 1})
    item["live"] = dict(main=item["main"], native=dict(
        boundaries=size, peak_halfwords=peak, above_80=high))
    return item


def shortlist(rows, **options):
    return pgo.shortlist(rows, native.ENTRY, native.GPU, native.WIDTH, **options)


class ScheduleProfile(unittest.TestCase):
    def test_tune_and_reapply(self):
        source = mixed()
        with TemporaryDirectory() as tmp:
            def build(tag,text):
                path = Path(tmp)/tag
                path.write_text(tag)
                row = record(tag)
                row["source"] = sha256(text.encode()).hexdigest()
                if tag == "left":
                    row["analysis"]["sites"] = [1]
                return path,row
            def measure(libs):
                self.assertNotIn("left",libs)
                return native.sweeps(libs,times={"right":[5]*8})
            path,profile = pgo.tune(source,native.ENTRY,native.GPU,native.WIDTH,
                                    build,measure,limit=64)
            self.assertEqual(path.name,"right")
            self.assertEqual(profile["screen_excluded"]["left"],"local memory")
            self.assertEqual(pgo.apply(source,profile,native.ENTRY,native.GPU,native.WIDTH),
                             dict(pgo.variants(source))["right"])
            for field,value in (("entry","x"),("width",64),("device",{}),("winner","left"),
                                ("source","0"*64),("input_source","0"*64)):
                with self.subTest(field=field),self.assertRaises(ValueError):
                    pgo.apply(source,{**profile,field:value},native.ENTRY,native.GPU,native.WIDTH)
            with self.assertRaises(ValueError):
                pgo.apply(source.replace("mk_device_7","mk_device_8"),profile,
                          native.ENTRY,native.GPU,native.WIDTH)
            with self.assertRaises(ValueError):
                pgo.tune(source,native.ENTRY,native.GPU,native.WIDTH,
                         lambda k,text:build(k,text+" "),measure)

    def test_variants_and_digest_replay(self):
        source = mixed()
        variants = dict(pgo.variants(source))
        self.assertEqual(variants["default"], source)
        self.assertEqual(variants["vector"], pe.lower(source))
        for policy in ("left", "right"):
            self.assertEqual(variants[policy], pe.lower(source, carry=policy, prologue=False))
            self.assertEqual(variants[policy+"_all"], pe.lower(source, carry=policy))
            for skip in (8, 16):
                other = variants[f"{policy}_skip{skip}"]
                both = {m[0] for m in funnel._FUNNEL.finditer(other)}
                self.assertEqual({int(m[3]) for m in funnel._FUNNEL.finditer(other)}, {skip})
                for side in ("earlier", "later"):
                    tag = f"{policy}_{side}{skip}"
                    remaining = {m[0] for m in funnel._FUNNEL.finditer(variants[tag])}
                    self.assertTrue(remaining < both)
                    self.assertEqual(variants[tag+"_all"], pe.vector(variants[tag])[0])
                    # The orientation selected for joining disappears from the plain shifts.
                    expected = {m[0] for m in funnel._FUNNEL.finditer(other)
                                if (int(m[2][8:]) > int(m[4][8:])) == (side == "earlier")}
                    self.assertEqual(remaining, expected)
            self.assertIn("reuse_"+policy, variants)
            self.assertIn("reuse_"+policy+"_all", variants)
        for name, text in variants.items():
            digest = sha256(text.encode()).hexdigest()
            self.assertEqual(pgo.regenerate(source, digest), (name, text))
        with self.assertRaises(ValueError):
            pgo.regenerate(source + "// edit", digest)
        self.assertEqual(list(pgo.variants("opaque")), [("default", "opaque")])
        self.assertEqual(list(dict(pgo.variants(example.module(32)))), ["default"])

    def test_rank_distinct_programs_and_exclude_controls_from_finalist(self):
        rows = {"default": native.record("default"), "control": record("control", 1),
                "spill": record("spill"), "a": record("a", 84, 2), "b": record("b", 84, 1),
                "c": record("c", 84, 1, 4), "d": record("d", 80, 0, 5),
                "copy": record("a")}
        rows["spill"]["pipeline"]["threadgroup_bytes"] = 4
        names, excluded = shortlist(rows, limit=3, controls=iter(["spill", "control"]))
        self.assertEqual(names, ["default", "spill", "control", "d", "b", "a"])
        self.assertEqual(excluded, {"spill": "local memory", "c": "timing budget",
                                    "copy": "same code as a"})
        profile = dict(measured=["default", "a", "b", "spill", "control", "d"],
                       excluded=excluded, medians_ns=dict(a=1, b=2, control=1, d=20))
        self.assertEqual(pgo.finalist(rows, profile, controls=iter(["control"])), "d")
        profile["measured"].remove("d")
        self.assertEqual(pgo.finalist(rows, profile, controls=["control"]), "a")
        profile["measured"] = ["default", "spill", "control"]
        self.assertIsNone(pgo.finalist(rows, profile, controls=["control"]))

    def test_reject_invalid_budget_and_controls(self):
        rows = {"default": record("default"), "a": record("a")}
        for bad in (0, True, 1.5):
            with self.assertRaises(ValueError):
                shortlist(rows, limit=bad)
        for bad in (["a", "a"], ["default"], ["unknown"]):
            with self.assertRaises(ValueError):
                shortlist(rows, controls=iter(bad))

    def test_inconsistent_or_incomplete_liveness_excluded(self):
        rows = {"default": native.record("default"), "ok": record("ok")}
        for field, value in (("peak_halfwords", True), ("peak_halfwords", 0),
                             ("peak_halfwords", 81), ("above_80", True), ("above_80", 1),
                             ("above_80", -1), ("boundaries", 3.0), ("boundaries", 2)):
            key = field + repr(value)
            rows[key] = record(key)
            rows[key]["live"]["native"][field] = value
        rows["missing"] = native.record("missing")
        rows["empty"] = dict(record("empty"), live=None)
        rows["null"] = record("null")
        rows["null"]["live"]["native"] = None
        rows["different"] = dict(record("different"), main="0"*64)
        rows["invalid"] = record("invalid")
        rows["invalid"]["main"] = rows["invalid"]["live"]["main"] = "same"
        names, excluded = shortlist(rows)
        self.assertEqual(names, ["default", "ok"])
        self.assertEqual(excluded, {k: "unknown liveness" for k in rows if k not in names})


if __name__ == "__main__":
    unittest.main()
