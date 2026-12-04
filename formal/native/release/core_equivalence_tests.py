"""Regression checks for transfer of native proofs after source example additions."""

from copy import deepcopy
import unittest

from core_equivalence import compare_core


class CoreEquivalenceTests(unittest.TestCase):
    def setUp(self):
        self.example = {"name":{"module":"m","name":"@example0"}, "callee":0, "args":[1],
                        "positive":True, "span":{"file":0, "lo":2, "hi":3}}
        self.reference = {"fns":[{"body":[1], "span":{"file":0,"lo":0,"hi":1}}], "spec_fns":[],
                          "lemmas":[], "types":[], "entry":None, "files":["m.mkt"], "package":"m",
                          "consts":[], "examples":[self.example]}
        self.candidate = deepcopy(self.reference)

    def test_example_numbering_and_additions(self):
        original = self.candidate["examples"][0]
        original["name"]["name"] = "@example1"
        original["span"]["hi"] = 5
        self.candidate["examples"].insert(0, {**deepcopy(self.example), "args":[7]})
        self.candidate["consts"].append({"name":{"module":"m", "name":"E"}, "public":False, "value":7})
        result = compare_core(self.reference, self.candidate)
        self.assertEqual((result["added_examples"], result["added_private_constants"]), (1, ["m::E"]))

    def test_changed_runtime_span_or_typed_operand(self):
        for field, value in (("span", {"file":0, "lo":0, "hi":2}), ("body", [True])):
            candidate = deepcopy(self.reference)
            candidate["fns"][0][field] = value
            with self.assertRaisesRegex(ValueError, "executable Core"):
                compare_core(self.reference, candidate)

    def test_changed_example_rejected_even_if_count_is_equal(self):
        self.candidate["examples"][0]["positive"] = False
        with self.assertRaisesRegex(ValueError, "source example"):
            compare_core(self.reference, self.candidate)

    def test_changed_existing_constant_rejected(self):
        constant = {"name":{"module":"m", "name":"E"}, "value":7, "public":False}
        self.reference["consts"] = [constant]
        self.candidate["consts"] = [{**constant, "value":8}]
        with self.assertRaisesRegex(ValueError, "existing constant"):
            compare_core(self.reference, self.candidate)


if __name__ == "__main__":
    unittest.main()
