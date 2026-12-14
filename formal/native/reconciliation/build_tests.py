#!/usr/bin/env python3
"""Exercise the maintainer Lean dependency scheduler without invoking Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import compare_batches as batches
else:
    import compare_batches as batches


class BuildTests(unittest.TestCase):
    def run_graph(self, sources, prove, names=None):
        with TemporaryDirectory() as tmp, patch.object(batches.verify, "prove", prove):
            output = Path(tmp)
            for name, text in sources.items():
                (output / (name + ".lean")).write_text(text)
            return batches.build(list(sources) if names is None else names, output, Path(tmp))

    def test_diamond(self):
        graph = {"End": "import A\nimport B", "B": "import Start",
                 "A": "  import\tStart -- direct dependency", "Start": "import Std"}
        completed = set()

        def prove(names, report, *_):
            name, = names
            deps = {"Start": set(), "A": {"Start"}, "B": {"Start"}, "End": {"A", "B"}}
            self.assertTrue(deps[name] <= completed)
            completed.add(name)
            return {"lean": "test"}

        self.assertEqual(self.run_graph(graph, prove).keys(), graph.keys())
        self.assertEqual(completed, graph.keys())

    def test_checker_failure_blocks_dependents(self):
        seen = []

        def reject(names, *_):
            seen.extend(names)
            raise ValueError("checker failed")

        with self.assertRaisesRegex(ValueError, "checker failed"):
            self.run_graph({"Child": "import Parent", "Parent": "import Std"}, reject)
        self.assertEqual(seen, ["Parent"])

    def test_bad_graphs(self):
        def unexpected(*_):
            self.fail("invalid graph reached the checker")

        for data, names, reason in [
            ({}, [], "empty"),
            ({"A": ""}, ["A", "A"], "duplicate"),
            ({"B": "import A"}, None, "missing"),
            ({"A": "import B", "B": "import A"}, None, "cyclic"),
            ({"A": "import B C"}, None, "unexpected"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                self.run_graph(data, unexpected, names)

    def test_inconsistent_toolchain(self):
        with self.assertRaisesRegex(ValueError, "different Lean versions"):
            self.run_graph({"A": "", "B": "import A"}, lambda names, *_: {"lean": names[0]})


if __name__ == "__main__":
    unittest.main()
