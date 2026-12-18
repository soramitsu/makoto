"""Check regeneration of the Windows diagnostic proof sources."""

from pathlib import Path
import tempfile
import unittest

import compare_targets
import diagnostic_schedules as diagnostics
import pair_controls
import pe_tests
import receipt
import write_schedules as writers


def inputs(machine):
    return {"pair": pe_tests.fixture(machine, pe_tests.INPUT + pe_tests.WORKSPACE),
            "workspace": pe_tests.fixture(machine, pe_tests.WORKSPACE),
            "octet": pe_tests.fixture(machine, pe_tests.INPUT)}


def graph(retries=1):
    # Each one-byte request has a failure, a stall and a successful response.
    links = [[retries, retries + 1, retries + 2] for _ in range(retries)] + [[], [], []]
    return [f"frame{i}" for i in range(len(links))], links


class DiagnosticComparisonTests(unittest.TestCase):
    def setUp(self):
        self.graphs = {case: graph() for case in diagnostics.CASES}

    def test_control_sources_cover_every_arrival_and_stability_range(self):
        for case in pair_controls.FAILURES:
            self.graphs[case] = graph(writers.PART)
        for arch, machine in pe_tests.TARGETS:
            sources = diagnostics.control_sources(arch, inputs(machine), self.graphs)
            expected = {"DiagnosticMain", "WorkspaceAll", "OctetAll", "PairAll",
                        "OctetReadParsed", "OctetReadFatal", "PairFirstReadParsed", "PairFirstReadFatal"}
            for case in pair_controls.FAILURES:
                module = pair_controls.scope(case)
                expected.update(module + suffix for suffix in ("Parsed", "Terminals", "StablePart0",
                                f"StablePart{writers.PART}", "Stable", "Arrivals", "All"))
                seconds = ("Fatal",) if case == "pair_second_read" else pair_controls.PATHS
                for first in pair_controls.PATHS:
                    for second in seconds:
                        part = module + first + second
                        expected.add(part)
                        self.assertIn(f"import {part}\n", sources[module + "Arrivals"])
                        self.assertIn(f"PairReached parsed frame0 {pair_controls.CUT[arch]} ", sources[part])
                stable = module + "Stable"
                self.assertIn(f"import {stable}Part{writers.PART}\n", sources[stable])
                self.assertIn(f"terminal{writers.PART + 2}", sources[stable + f"Part{writers.PART}"])
                title = case + ("_fatal" if case == "pair_second_read" else "_failure")
                self.assertIn(f"theorem {title} ", sources[module + "All"])
                self.assertIn(f"@{module}.{title}\n", sources["PairAll"])
            self.assertEqual(set(sources), expected)

    def test_changed_pair_image_affects_every_parsed_pair_proof(self):
        for arch, machine in pe_tests.TARGETS:
            original = inputs(machine)
            before = diagnostics.control_sources(arch, original, self.graphs)
            changed = dict(original, pair=original["octet"])
            after = diagnostics.control_sources(arch, changed, self.graphs)
            self.assertEqual({name for name in before if before[name] != after[name]},
                             {"DiagnosticMain", "PairFirstReadParsed", "PairSecondReadParsed",
                              "PairFirstAllocParsed", "PairSecondAllocParsed"})

    def test_controls_use_the_corresponding_diagnostic_table(self):
        images = inputs(0x8664)
        original = diagnostics.control_sources("x86_64", images, self.graphs)
        for case, module in (("workspace_alloc", "WorkspaceAll"), ("octet_read", "OctetReadFatal"),
                             ("pair_first_read", "PairFirstReadFatal")):
            changed = dict(self.graphs, **{case: graph(2)})
            after = diagnostics.control_sources("x86_64", images, changed)
            self.assertEqual({name for name in original if original[name] != after[name]}, {module})
        self.graphs["pair_first_alloc"][1][0] = [2, 1, 3]
        after = diagnostics.control_sources("x86_64", images, self.graphs)
        self.assertEqual({name for name in original if original[name] != after[name]}, {"PairFirstAllocTerminals"})

    def test_missing_rows_or_ambiguous_terminals_fail(self):
        images = inputs(0x8664)
        for case in diagnostics.CASES:
            changed = dict(self.graphs)
            del changed[case]
            with self.subTest(case=case), self.assertRaises(ValueError):
                diagnostics.control_sources("x86_64", images, changed)
            changed[case] = (["frame0"], [])
            with self.subTest(case=case), self.assertRaises(ValueError):
                diagnostics.control_sources("x86_64", images, changed)
        self.graphs["pair_second_read"][1][0] = [1, 1, 3]
        with self.assertRaisesRegex(ValueError, "final responses"):
            diagnostics.control_sources("x86_64", images, self.graphs)

    def test_archive_comparison_rejects_substituted_proofs(self):
        arch, images = "x86_64", inputs(0x8664)
        modules = diagnostics.control_sources(arch, images, self.graphs)
        entries = {}
        for case, (name, trigger, message, live) in diagnostics.CASES.items():
            binary = images[name]
            module = "".join(word.capitalize() for word in case.split("_"))
            frames, links = self.graphs[case]
            size = len(frames)
            title = case + "_diagnostic"
            entries[case] = dict(artifact=receipt.digest("artifact", binary), trigger=trigger,
                                 message_hex=message.hex(), live=live, theorem=title,
                                 frames=size, responses=sum(map(len, links)))
            modules[module + "Data"] = diagnostics.diagnostic_data(
                module, arch, binary, trigger, message, live, frames)
            part = module + "Part0"
            modules[part], ranges = diagnostics.diagnostic_part(module, size, 0, links)
            modules[module + "Result"] = diagnostics.diagnostic_join(module, [part], ranges, size, title)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, code in modules.items():
                (root / f"{name}.lean").write_bytes(code.encode())

            def check():
                compare_targets.check_controls(root, arch, images, dict(entries=entries), False)

            check()
            for name in ("PairAll", "PairSecondAllocStablePart0", "PairSecondReadByteFatal", "DiagnosticMain"):
                path = root / f"{name}.lean"
                changed = modules[name].replace("Second", "First").replace("pair_second", "pair_first")
                path.write_bytes(changed.encode())
                with self.subTest(module=name), self.assertRaisesRegex(ValueError, name):
                    check()
                path.write_bytes(modules[name].encode())


if __name__ == "__main__":
    unittest.main()
