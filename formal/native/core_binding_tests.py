"""Check that audit bindings survive renumbering and reject different call targets or contracts."""
import copy
import unittest

from core_binding import binding_digest, compare_core


class CoreBindingTests(unittest.TestCase):
    def test_transfer_adapter(self):
        core = dict(entry=None, files=[], fns=[], lemmas=[], package="m", spec_fns=[],
                    types=[], consts=[], examples=[])
        report = compare_core(core, dict(reversed(list(core.items()))))
        self.assertEqual(report["added_examples"], 0)
        with self.assertRaisesRegex(ValueError, "executable Core"):
            compare_core(core, dict(core, package="other"))

    def setUp(self):
        self.functions = [{"name":{"module":"m","name":name}} for name in ("a","b")]
        self.core = {"fns": self.functions, "spec_fns": list(reversed(self.functions))}
        self.fragment = {"body":{"Call":{"callee":{"Fn":0},"args":[]}}, "ensures":{"Call":[1,[]]}}

    def test_reordering_tables_preserves_binding(self):
        renumbered = {k: list(reversed(v)) for k, v in self.core.items()}
        updated = copy.deepcopy(self.fragment)
        updated["body"]["Call"]["callee"]["Fn"] = 1
        updated["ensures"]["Call"][0] = 0
        self.assertEqual(binding_digest(self.core, self.fragment), binding_digest(renumbered, updated))

    def test_target_and_specification_are_bound(self):
        for key in ("body","ensures"):
            changed = copy.deepcopy(self.fragment)
            if key == "body":
                changed[key]["Call"]["callee"]["Fn"] = 1
            else:
                changed[key]["Call"][0] = 0
            self.assertNotEqual(binding_digest(self.core, self.fragment), binding_digest(self.core, changed))

    def test_source_spans_are_retained_by_default(self):
        before = {"span": {"file": 0, "lo": 7, "hi": 8}, "body": self.fragment}
        after = copy.deepcopy(before)
        after["span"]["lo"] = 6
        self.assertNotEqual(binding_digest(self.core, before), binding_digest(self.core, after))
        self.assertEqual(binding_digest(self.core, before, source_locations=False),
                         binding_digest(self.core, after, source_locations=False))
        after["body"]["ensures"]["Call"][0] = 0
        self.assertNotEqual(binding_digest(self.core, before, source_locations=False),
                            binding_digest(self.core, after, source_locations=False))

    def test_malformed_source_location_is_never_erased(self):
        for span in ({"file": 0, "lo": 0}, {"file": True, "lo": 1, "hi": 2},
                     {"file": 0, "lo": 1, "hi": 2, "operand": 3}):
            with self.assertRaisesRegex(ValueError, "source location"):
                binding_digest(self.core, {"span": span}, source_locations=False)

    def test_duplicate_names(self):
        self.core["fns"] = [self.functions[0]] * 2
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            binding_digest(self.core, self.fragment)

    def test_malformed_indices(self):
        for invalid in (-1, 2, True, "a"):
            for fragment in ({"Call":[invalid, []]}, {"Call":{"callee":{"Fn":invalid}}}):
                with self.assertRaises(ValueError):
                    binding_digest(self.core, fragment)


if __name__ == "__main__":
    unittest.main()
