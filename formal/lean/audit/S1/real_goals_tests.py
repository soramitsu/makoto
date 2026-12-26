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
        self.expected = dict(name="demo", entry=0, core="sha256:" + real.sha(b"makoto.core.v1\0" + self.raw),
                             definitions="defs", prelude="prelude", bodies=bodies, goals=[
                                 dict(id="main::main#s2.assert.1", item="main::main", kind="function",
                                      text=text, goal="first", **{"class": "assert"}),
                                 dict(id="main::@example1#d.example.1", item="main::@example1", kind="example",
                                      text=None, goal="second", **{"class": "example"})])
        self.actual = dict(name="demo", entry=0, run="unit", accepted=False, layered=True, bodies=[
            dict(row, static=i < 2, goals=goals) for i, (row, goals) in
            enumerate(zip(bodies, ([text], [], None), strict=True))])

    def test_zero_goals_is_different_from_refusal(self):
        result = real.compare("demo", self.raw, self.expected, self.actual)
        self.assertEqual((result["bodies"], result["equal"], result["matched"], result["total"]), (3, 2, 1, 2))
        self.assertEqual(result["refused"], {"main::unsupported": 0})
        self.assertEqual(result["other"], {"example": 1})
        self.assertEqual(result["matched_ids"], ["main::main#s2.assert.1"])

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
                   core=self.expected["core"], obligations=self.expected["goals"])
        real.release("demo", self.expected, doc)
        for change in (lambda d: d["obligations"].reverse(), lambda d: d["obligations"].pop(),
                       lambda d: d["obligations"][1].update(goal="different"),
                       lambda d: d["toolchain"].update(ukehi_rules=2), lambda d: d.update(core="changed")):
            bad = deepcopy(doc)
            change(bad)
            with self.assertRaises(ValueError):
                real.release("demo", self.expected, bad)


if __name__ == "__main__":
    unittest.main()
