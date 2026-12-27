"""A scalar success is distinct from an unsupported body or a missing claim."""
import json
from pathlib import Path
import tempfile
import unittest

import gate_bundle as bundle


class Comparison(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "app.json"
        raw = json.dumps(dict(package="app", entry=0, fns=[
            dict(name=dict(module="main", name=name), body=[]) for name in ("a", "b")])).encode()
        self.path.write_bytes(raw)
        inventory = [dict(id=i, name="main::" + tag) for i, tag in enumerate("ab")]
        self.goals = [dict(item="main::a", id=f"main::a#s{i}.assert.1",
                           kind="function", text=f"#s{i}.assert.1 [] [] t") for i in (0, 1)]
        self.expected = dict(name="app", entry=0, core=bundle.cert.identity.tagged("core", raw),
                             bodies=inventory, goals=self.goals)
        self.lines = [g["text"] for g in self.goals]
        self.observed = dict(name="app", entry=0, bodies=[dict(inventory[0], goals=self.lines),
                                                        dict(inventory[1], goals=None)])

    def compare(self):
        return bundle.compare(self.path, self.expected, self.observed)

    def test_empty_success_and_refusal(self):
        self.assertEqual(self.compare()["accepted"], ["main::a"])
        self.observed["bodies"][1]["goals"] = []
        self.assertEqual(self.compare()["accepted"], ["main::a", "main::b"])
        self.assertEqual(self.compare()["matched"], [g["id"] for g in self.goals])

    def test_missing_or_reordered_claims(self):
        for changed in ([], self.lines[:1], self.lines[::-1], self.lines * 2):
            self.observed["bodies"][0]["goals"] = changed
            with self.assertRaises(ValueError):
                self.compare()

    def test_changed_identifier(self):
        self.goals[0]["id"] = "main::a#s2.assert.1"
        with self.assertRaises(ValueError):
            self.compare()

    def test_changed_inventory(self):
        self.observed["bodies"].reverse()
        with self.assertRaises(ValueError):
            self.compare()

    def test_changed_bytes(self):
        self.path.write_bytes(self.path.read_bytes() + b" ")
        with self.assertRaises(ValueError):
            self.compare()


if __name__ == "__main__":
    unittest.main()
