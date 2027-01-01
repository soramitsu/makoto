"""Offline regression tests for comparing the configuration proof inventory."""
from collections import Counter
from contextlib import redirect_stdout
import hashlib
import io
import unittest

if __package__:
    from . import check, vectors
else:
    import check
    import vectors


def report(*verdicts):
    return {
        "package": "iroha_config_base",
        "profile": "makoto-linear/4",
        "source_tree": "tree",
        "definition_admission_error": None,
        "unadmitted_definitions": [],
        "total": len(verdicts),
        "replayed": sum(verdicts),
        "open": len(verdicts) - sum(verdicts),
        "obligations": [
            {"id": f"read#s{i}", "class": "assert", "goal_digest": str(i), "replayed": ok,
             "open_reason": None if ok else "unsupported"}
            for i, ok in enumerate(verdicts)
        ],
    }


class InventoryTests(unittest.TestCase):
    def test_more_proofs_cannot_hide_a_reopened_assertion(self):
        expected = check.summary(report(True, False, False))
        with self.assertRaisesRegex(ValueError, "read#s0"):
            check.compare(check.summary(report(False, True, True)), expected)

    def test_order_and_identity_are_checked_even_when_all_replay(self):
        expected = check.summary(report(True, True))
        for field in ("id", "goal_digest", "class", "source_tree", "order"):
            with self.subTest(field=field):
                data = report(True, True)
                if field == "order":
                    data["obligations"].reverse()
                elif field == "source_tree":
                    data[field] = "new"
                else:
                    data["obligations"][0][field] = "new"
                with self.assertRaisesRegex(ValueError, "inventory"):
                    check.compare(check.summary(data), expected)

    def test_malformed_or_incomplete_reports_are_rejected(self):
        with self.assertRaises(ValueError):
            check.summary(report())
        for key, bad in (("profile", "saniwa/0.1"), ("total", 3), ("replayed", 2),
                         ("replayed", True), ("open", True),
                         ("open", 0), ("definition_admission_error", "failed"),
                         ("unadmitted_definitions", ["read"])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                check.summary({**report(False, True), key: bad})
        for key, bad in (("id", "read#s1"), ("replayed", 0), ("open_reason", None)):
            data = report(False, True)
            data["obligations"][0][key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                check.summary(data)

    def test_complete_requires_all_proofs_even_if_baseline_has_gaps(self):
        expected = check.summary(report(False, True))
        with redirect_stdout(io.StringIO()):
            check.compare(expected, expected)
            with self.assertRaisesRegex(ValueError, "1 open"):
                check.compare(expected, expected, require_complete=True)
            check.compare(check.summary(report(True, True)), expected, require_complete=True)


class ControlTests(unittest.TestCase):
    def test_decoded_path_limits_and_component_limits_are_independent(self):
        rows = list(vectors.path_boundaries())
        self.assertEqual(len({(doc, key) for _, doc, key, *_ in rows}), 456)
        accepted, refused = b"ok([()])", b"refused"
        # The original reference, Rust toml 1.1.8+spec-1.1.0, stops at 80 components.
        table = {
            (accepted, accepted): 48,
            (refused, refused): 298,
            (accepted, refused): 74,
            (refused, accepted): 36,
        }
        self.assertEqual(Counter((native, crate) for _, _, _, native, _, crate in rows), table)
        self.assertEqual(vectors.CRATE_PATHS, table)
        # The recorded reference is another program, tomllib in Python 3.15.3, because
        # only Cargo builds the crate. It has no limit, so it accepts 144 more paths.
        self.assertEqual(Counter((native, recorded) for _, _, _, native, recorded, _ in rows), {
            (accepted, accepted): 122,
            (refused, refused): 228,
            (refused, accepted): 106,
        })

    def test_recorded_answers_cover_every_query(self):
        answers = vectors.RECORDED.read_bytes()
        self.assertEqual(hashlib.sha256(answers).hexdigest(), vectors.RECORDED_SHA256)
        self.assertEqual(len(answers.splitlines()), 2016)

    def test_mutation_must_be_unique_in_the_selected_function(self):
        text = "fn a() {\n    ok();\n}\nfn b() {\n    ok();\n}\n"
        self.assertEqual(check.controls.edit(text, "a", "ok()", "bad()"),
                         text.replace("ok()", "bad()", 1))
        for source in (text.replace("ok()", "other()"), text.replace("ok()", "ok(); ok()")):
            with self.assertRaisesRegex(ValueError, "one occurrence"):
                check.controls.edit(source, "a", "ok()", "bad()")

    def test_only_the_expected_proof_refusal_counts(self):
        proved = {"kind": "obligation", "status": "proved", "id": "test#1"}
        opened = {"kind": "obligation", "status": "open", "id": "test#2"}
        diagnostic = {"kind": "diagnostic", "code": "K0201"}
        records = [proved, diagnostic, opened]
        self.assertEqual(check.controls.outcomes(records, 1, ["test#2"]), ["test#1", "test#2"])
        self.assertEqual(check.controls.outcomes([proved], 0, []), ["test#1"])
        for rows, status, expected in (
            ([], 0, []), (records, 0, ["test#2"]), (records, -9, ["test#2"]),
            (records, 1, ["test#1"]), (records + [proved], 1, ["test#2"]),
            ([opened], 1, ["test#2"]), ([dict(diagnostic, code="K0208"), opened], 1, ["test#2"]),
        ):
            with self.subTest(rows=rows, status=status, expected=expected):
                with self.assertRaises(ValueError):
                    check.controls.outcomes(rows, status, expected)


if __name__ == "__main__":
    unittest.main()
