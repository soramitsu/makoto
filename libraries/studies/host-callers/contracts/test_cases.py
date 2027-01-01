"""The exact public declarations and the generation of the shared contract table."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from contracts import attach, attach_models, equations


class BoundaryContracts(unittest.TestCase):
    def test_models_are_independent_of_input_vectors(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            source = directory / "pkg/src"
            source.mkdir(parents=True)
            spec, body = source / "rate.spec.mkt", source / "rate.mkt"
            spec.write_text("pub fn price(x: u8) -> u8;\n")
            body.write_text("fn unit() -> u8 { 1 }\npub fn price(x: u8) -> u8 { unit() }\n")
            a, b = "sha256:" + "1" * 64, "sha256:" + "2" * 64
            self.assertEqual(attach_models(directory, {"rate::price": a, "rate::unit": b}), 2)
            self.assertTrue(spec.read_text().startswith(f'#[contract_model("{a}")]\npub fn price'))
            self.assertTrue(body.read_text().startswith(f'#[contract_model("{b}")]\nfn unit'))
            self.assertNotIn(a, body.read_text())

    def test_vectors_must_be_the_pinned_table(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "equations"
            path.write_text("rate::price\t(1) => (1)\n")
            with self.assertRaisesRegex(ValueError, "Unexpected contract equations"):
                equations(path)

    def test_exact_head_and_private_helper(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            source = directory / "pkg/src"
            source.mkdir(parents=True)
            spec, body = source / "rate.spec.mkt", source / "rate.mkt"
            spec.write_text("pub fn price(x: u8) -> u8;\n")
            body.write_text("fn price_unit() -> u8 { 1 }\npub fn price(x: u8) -> u8 { price_unit() }\n")
            rows = {"rate::price": {"(2) => (1)", "(1) => (1)"}, "rate::price_unit": {"() => (1)"},
                    "other::price": {"(2) => (2)"}}
            self.assertEqual(attach(directory, rows), (2, 3))
            self.assertEqual(spec.read_text(), '#[contract_cases(\n    "(1) => (1)",\n    "(2) => (1)"\n)]\n'
                                                'pub fn price(x: u8) -> u8;\n')
            self.assertEqual(body.read_text().count("#[contract_cases("), 1)
            self.assertIn('    "() => (1)"\n)]\nfn price_unit', body.read_text())
            with self.assertRaisesRegex(ValueError, "Missing declaration"):
                attach(directory, {"rate::missing": {"() => (0)"}})


if __name__ == "__main__":
    unittest.main()
