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
from contracts import attach, attach_models, equations, models, stream_blake3, symbolic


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

    def test_symbolic_pair_uses_preconditions_and_all_outputs(self):
        name, source = symbolic.caller("""pub fn store(a: &mut [u8], b: &mut [u8], src: &[u8], n: usize) -> bool
            requires n <= a.len() && n <= b.len() && n <= src.len()
            ensures result ==> n > 0;
        """)
        self.assertEqual(name, "store")
        self.assertIn("requires other_n <= other_a.len() && other_n <= other_b.len() && other_n <= src.len()", source)
        self.assertIn("requires a == other_a && b == other_b && n == other_n", source)
        self.assertIn("store(&mut a, &mut b, &src, n);", source)
        self.assertIn("store(&mut other_a, &mut other_b, &src, other_n);", source)
        self.assertIn("assert first_value == second_value && a == other_a && b == other_b;", source)
        _, unit = symbolic.caller("fn swap(a: &mut u8, b: &mut u8) {")
        self.assertIn("assert a == other_a && b == other_b;", unit)
        self.assertNotIn("first_value", unit)
        _, inline = symbolic.caller("fn read(n: usize) -> Option<[u8; 16]> requires n < 2;")
        self.assertIn("requires other_n < 2", inline)
        for unsupported in ["fn generic<T>(x: T) -> T {", "fn effect(x: u8) uses io {", "fn noop() {"]:
            with self.subTest(signature=unsupported), self.assertRaises(RuntimeError):
                symbolic.caller(unsupported)

    def test_symbolic_copy_requires_pinned_sources_and_model_identity(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            export = root / "export"
            src = export / "app/src"
            src.mkdir(parents=True)
            (src.parent / "Kamotsu.toml").write_text(
                '[package]\nname="app"\nversion="0.1.0"\nedition="2027"\n'
                '[toolchain]\nmakoto="0.2.0"\nproof_profile="makoto-linear/4"\n[library]\nmodules=["rate"]\n')
            spec, body = src / "rate.spec.mkt", src / "rate.mkt"
            spec.write_text("pub fn price(x: u8) -> u8;\n")
            body.write_text("pub fn price(x: u8) -> u8 { x }\n")
            pins = {"rate::price": "sha256:" + "1" * 64}
            attach_models(export, pins)
            original = symbolic.coverage.inventory(export)[2]
            with (
                patch.object(symbolic.contracts, "inventory", return_value={"app": {"strengthened": original}}),
                patch.object(symbolic.contracts, "models", return_value=pins),
            ):
                items, tree = symbolic.prepare(export, "app", root / "pairs")
                self.assertEqual(items, {"rate::symbolic_pair_price"})
                self.assertEqual(tree, symbolic.coverage.inventory(root / "pairs")[2])
                self.assertNotEqual(original, tree)
                self.assertEqual(symbolic.coverage.inventory(export)[2], original)
                with patch.dict(pins, {"rate::price": "sha256:" + "2" * 64}):
                    with self.assertRaisesRegex(RuntimeError, "Unexpected model"):
                        symbolic.prepare(export, "app", root / "other-pin")
                body.write_text(body.read_text().replace("{ x }", "{ 0 }"))
                with self.assertRaisesRegex(RuntimeError, "pinned"):
                    symbolic.prepare(export, "app", root / "changed")

    def test_symbolic_report_binds_original_and_added_obligations(self):
        tree = "sha256:" + "1" * 64
        base = symbolic.coverage.MODULAR
        first, second, third = ("rate::symbolic_pair_" + f for f in ("price", "fee", "unit"))
        items = {first, second, third}

        def row(item, profile=base):
            key = item + "#s2.assert.1"
            return {"id": key, "class": "assert", "replayed": True, "open_reason": None,
                    "translation": "direct", "evidence_profile": profile,
                    "goal_digest": "sha256:" + sha256(key.encode()).hexdigest()}

        rows = [row("rate::original"), row(first, symbolic.PROFILE), row(second, symbolic.PROFILE), row(third)]
        inventory = {"app": {
            "functions": 3, "total": 1,
            "ordered_ids_and_classes": sha256(b"rate::original#s2.assert.1\tassert\n").hexdigest(),
            "symbolic_assertions_sha256": sha256(
                b"rate::symbolic_pair_fee#s2.assert.1\nrate::symbolic_pair_price#s2.assert.1\n"
            ).hexdigest(),
        }}
        with TemporaryDirectory() as tmp, patch.object(symbolic.contracts, "inventory", return_value=inventory):
            path = Path(tmp) / "coverage.json"

            def check(records, **changes):
                n = len(records)
                report = dict(package="app", profile=base, source_tree=tree, obligations=records,
                              total=n, replayed=n, open=0, definition_admission_error=None,
                              unadmitted_definitions=[], translation_counts={"direct": n}, open_reasons={})
                path.write_text(json.dumps(report | changes))
                symbolic.check("app", items, tree, path)

            with redirect_stdout(StringIO()):
                check(rows)
            with self.assertRaisesRegex(ValueError, "Source tree mismatch"):
                check(rows, source_tree="sha256:" + "0" * 64)
            with self.assertRaisesRegex(ValueError, "translation_counts"):
                check(rows, translation_counts={"direct": 1})
            with self.assertRaisesRegex(RuntimeError, "Original ordered"):
                check([row("rate::other"), *rows[1:]])
            with self.assertRaisesRegex(RuntimeError, "distinct assertion"):
                check([*rows[:3], rows[3] | {"id": first + "#s3.assert.1"}])
            # Preserve the count of symbolic proofs, but change which callers used them.
            with self.assertRaises(RuntimeError):
                check([*rows[:2], row(second), row(third, symbolic.PROFILE)])
            for profile in ["makoto-linear/4-contract-models/1", "makoto-linear/4-finite-contracts/1"]:
                with self.subTest(profile=profile), self.assertRaises(RuntimeError):
                    check([*rows[:3], row(third, profile)])
            failed = rows[3] | dict(replayed=False, translation=None, evidence_profile=None, open_reason="unknown")
            with self.assertRaisesRegex(RuntimeError, "Unproved obligations"):
                check([*rows[:3], failed], replayed=3, open=1, translation_counts={"direct": 3},
                      open_reasons={"unknown": 1})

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
