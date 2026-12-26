"""Small controls for the real-package comparison, independent of Lean and Cargo."""

from copy import deepcopy
import json
import unittest

import real_goals as real


class Comparison(unittest.TestCase):
    def setUp(self):
        funcs = [{"name": {"module": "main", "name": name}, "body": []}
                 for name in ("main", "empty", "unsupported")]
        self.raw = json.dumps(dict(package="demo", fns=funcs, entry=0)).encode()
        bodies = [{"id": i, "name": "main::" + f["name"]["name"]} for i, f in enumerate(funcs)]
        text = "#s2.assert.1 [x0_a:Int] [(ge v0 i0)] (lt v0 i256)"
        self.expected = dict(name="demo", rules=1, entry=0, core="sha256:" + real.sha(b"makoto.core.v1\0" + self.raw),
                             definitions="defs", prelude="prelude", bodies=bodies, goals=[
                                 dict(id="main::main#s2.assert.1", item="main::main", kind="function",
                                      text=text, goal="first", **{"class": "assert"}),
                                 dict(id="main::@example1#d.example.1", item="main::@example1", kind="example",
                                      text=None, goal="second", **{"class": "example"})])
        self.actual = dict(name="demo", entry=0, run="unit", accepted=False, layered=True, modeled=False, bodies=[
            dict(row, static=i < 2, goals=goals, lemma_laws=None if goals is None else [],
                 law_checks=None if goals is None else [])
            for i, (row, goals) in
            enumerate(zip(bodies, ([text], [], None), strict=True))])

    def test_zero_goals_is_different_from_refusal(self):
        result = real.compare("demo", self.raw, self.expected, self.actual)
        self.assertEqual((result["bodies"], result["equal"], result["matched"], result["total"]), (3, 2, 1, 2))
        self.assertEqual(result["refused"], {"main::unsupported": 0})
        self.assertEqual(result["other"], {"example": 1})
        self.assertEqual(result["matched_ids"], ["main::main#s2.assert.1"])

    def test_declaration_inventory_and_order(self):
        program = json.loads(self.raw)
        program.update(spec_fns=[], lemmas=[], examples=[dict(name=dict(module="main", name="@example1"))])
        raw = json.dumps(program).encode()
        expected = deepcopy(self.expected)
        expected["core"] = "sha256:" + real.sha(b"makoto.core.v1\0" + raw)
        first, last = "#d.example.1 [] [] t", "#d.example.2 [] [] f"
        goal = expected["goals"][1]
        goal["text"] = first
        expected["goals"].append(dict(goal, id="main::@example1#d.example.2", text=last))
        row = dict(kind="example", name="main::@example1", goals=[first, last])
        actual = dict(self.actual, declarations=[row])
        result = real.compare("demo", raw, expected, actual, declarations=True)
        self.assertEqual((result["matched"], result["compared"], result["total"]), (1, 3, 3))
        for changes in ([], [row, row], [dict(row, goals=None)], [dict(row, kind="lemma")],
                        [dict(row, goals=[last, first])], [dict(row, goals=[first])],
                        [dict(row, goals=[first, last.replace(" f", " t")])]):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                real.compare("demo", raw, expected, dict(actual, declarations=changes), declarations=True)

    def test_extra_laws_cannot_replace_a_production_goal(self):
        actual = deepcopy(self.actual)
        row = actual["bodies"][0]
        law = row["goals"][0].replace(".assert.", ".lemma_law.")
        row["lemma_laws"] = [law]
        row["law_checks"] = [False]
        result = real.compare("demo", self.raw, self.expected, actual)
        self.assertEqual(result["lemma_laws"], {"main::main#s2.lemma_law.1": law})
        self.assertEqual((result["matched"], result["additional"]), (1, 1))
        self.assertEqual(result["recognized"], 0)
        row["law_checks"] = [True]
        self.assertEqual(real.compare("demo", self.raw, self.expected, actual)["law_checks"],
                         ["main::main#s2.lemma_law.1"])
        self.assertFalse(real.compare("demo", self.raw, self.expected, actual)["modeled"])
        for checks in ([], [1], [None], [True, False]):
            row["law_checks"] = checks
            with self.assertRaises(ValueError):
                real.compare("demo", self.raw, self.expected, actual)
        row["law_checks"] = [False]
        for extra in (None, [law, law], row["goals"], [law + "?"]):
            row["lemma_laws"] = extra
            with self.assertRaises(ValueError):
                real.compare("demo", self.raw, self.expected, actual)
        row.update(goals=[], lemma_laws=[law])
        with self.assertRaisesRegex(ValueError, "obligation 1"):
            real.compare("demo", self.raw, self.expected, actual)

    def test_changed_or_missing_rows(self):
        for value in ("x0_a", "Int", "s2", "assert", "ge v0", "i256"):
            actual = deepcopy(self.actual)
            goals = actual["bodies"][0]["goals"]
            goals[0] = goals[0].replace(value, "changed")
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "obligation 1"):
                real.compare("demo", self.raw, self.expected, actual)
        for change in (lambda obs: obs["bodies"].pop(), lambda obs: obs.update(accepted=True),
                       lambda obs: obs["bodies"][0].update(goals=[]), lambda obs: obs["bodies"].reverse()):
            actual = deepcopy(self.actual)
            change(actual)
            with self.assertRaises(ValueError):
                real.compare("demo", self.raw, self.expected, actual)
        with self.assertRaises(ValueError):
            real.compare("demo", self.raw + b" ", self.expected, self.actual)
        bad = deepcopy(self.expected)
        bad["goals"].append(bad["goals"][0])
        with self.assertRaisesRegex(ValueError, "invalid obligation"):
            real.compare("demo", self.raw, bad, self.actual)

    def test_released_order_includes_non_function_items(self):
        doc = dict(package=dict(name="demo", kind="bin"), codegen=dict(target="aarch64-pc-windows-msvc"),
                   toolchain=dict(ukehi_rules=1, prelude="prelude"), definitions="defs",
                   core=self.expected["core"], obligations=self.expected["goals"], assumptions=[])
        real.release("demo", self.expected, doc)
        for change in (lambda d: d["obligations"].reverse(), lambda d: d["obligations"].pop(),
                       lambda d: d["obligations"][1].update(goal="different"),
                       lambda d: d["toolchain"].update(ukehi_rules=2), lambda d: d.update(core="changed"),
                       lambda d: d.update(assumptions=["unchecked"])):
            bad = deepcopy(doc)
            change(bad)
            with self.assertRaises(ValueError):
                real.release("demo", self.expected, bad)

    def test_services_require_rules_two(self):
        service = dict(self.expected, name="gate", rules=2)
        doc = dict(package=dict(name="gate", kind="bin"), codegen=dict(target="x86_64-pc-windows-msvc"),
                   toolchain=dict(ukehi_rules=2, prelude="prelude"), definitions="defs",
                   core=service["core"], obligations=service["goals"], assumptions=[])
        real.release("gate", service, doc)
        for observed, published in ((1, 2), (2, 1), (1, 1), (2, True)):
            doc["toolchain"]["ukehi_rules"] = published
            with self.subTest(observed=observed, published=published), self.assertRaises(ValueError):
                real.release("gate", dict(service, rules=observed), doc)


if __name__ == "__main__":
    unittest.main()
