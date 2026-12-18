"""The exact public declarations and the generation of the shared contract table."""
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from contracts import attach, attach_models, equations, models, stream_blake3


class BoundaryContracts(unittest.TestCase):
    def test_models_cover_the_previous_vector_families(self):
        self.assertEqual(models().keys(), equations().keys())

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

    def test_complete_union_has_unique_inputs(self):
        tables = equations()
        self.assertEqual(len(tables), 182)
        self.assertEqual(sum(map(len, tables.values())), 4095)
        rows = sha256()
        for name, cases in sorted(tables.items()):
            self.assertEqual(len({row.split(" => ")[0] for row in cases}), len(cases), name)
            for row in sorted(cases):
                rows.update(f"{name}\t{row}\n".encode())
        self.assertEqual(rows.hexdigest(), "71f260d34e6ebf9c485fd09d1dbe1c4c2a4c5b8f45774ebe4b4f46426afe8a52")

    def test_reference_digests(self):
        self.assertEqual(stream_blake3._digest(b"").hex(),
                         "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")
        self.assertEqual(stream_blake3._digest(b"abc").hex(),
                         "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85")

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
