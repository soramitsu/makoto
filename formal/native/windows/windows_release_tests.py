"""Native Windows gate controls that can also run on the proof host."""

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile

from approval_tests import credentials, environment


GATE = runpy.run_path(str(Path(__file__).resolve().parents[3] / "scripts/check-windows-release.py"))
SCRIPTS = Path(__file__).resolve().parents[3] / "scripts"
with patch.object(sys, "path", [str(SCRIPTS), *sys.path]):
    REVIEWS = runpy.run_path(str(SCRIPTS / "check-windows-reviews.py"))


class WindowsReleaseTests(unittest.TestCase):
    def test_operator_approval_transport_never_supplies_its_own_policy(self):
        policies, groups = credentials([b"subject", b"other"])
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, environment(policies, groups)):
            root = Path(tmp)
            directory, reviews = REVIEWS["operator_inputs"](root)
            self.assertEqual({p.stem: p.read_bytes().decode() for p in directory.glob("*.toml")}, policies)
            self.assertEqual({d.name: {p.stem: p.read_bytes().hex() for p in d.glob("*.sig")}
                              for d in reviews.iterdir()}, groups)
        for malformed in ({}, {"../escape": {}}, {"0" * 64: {"../escape": "ab" * 64}},
                          {"0" * 64: {"1" * 64: "ff"}}, {"0" * 64: {"1" * 64: None}}):
            with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, environment(policies, malformed)):
                with self.assertRaises(ValueError):
                    REVIEWS["operator_inputs"](Path(tmp))
                self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_public_ci_approvals_are_decoded_but_never_promoted(self):
        approvals = SCRIPTS / "windows-reviews/signatures.json"
        data = json.loads(approvals.read_bytes())
        groups = {item["digest"]: {data["reviewer"]: item["signature"]}
                  for item in data["approvals"].values()}
        policies = {p.stem: p.read_text(encoding="utf-8") for p in (approvals.parent / "policies").glob("*.toml")}
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, environment(policies, groups)):
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, "fixture"):
                REVIEWS["operator_inputs"](root)
            REVIEWS["unpack_approvals"](approvals, root / "fixture")
            self.assertEqual({p.parent.name: {p.stem: p.read_bytes().hex()}
                              for p in (root / "fixture").rglob("*.sig")}, groups)
            self.assertEqual(len(groups), 13)

    def test_operator_review_is_bound_to_every_reproduced_byte(self):
        subject = b'{"package":"gate"}'
        inputs = credentials([subject])
        approved = REVIEWS["approval"].record("gate", subject, inputs)
        pin = approved["subject"]
        image = b"MZ" + bytes(58) + b"\x40\0\0\0PE\0\0\x64\x86"
        generated = {"gate.exe": image, "gate.ofuda": b"certificate", "gate.evidence/pin": b"witness"}
        files = {**generated, "subject.json": subject, "Kamotsu.lock": b"lock"}

        def compiler(command, *, cwd, **kwargs):
            if command[3] == "review":
                (cwd / "subject.json").write_bytes(subject)
                records = [dict(kind="review", digest=pin)]
            else:
                self.assertEqual(command[-2:], ["--expect-review", pin])
                build = command[3] == "build"
                if build:
                    (cwd / "Kamotsu.lock").write_bytes(files["Kamotsu.lock"])
                    release = "a" * 64
                    for name, data in generated.items():
                        path = cwd / "target/releases" / release / name
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.write_bytes(data)
                    (cwd / "target/release").write_bytes((release + "\n").encode())
                records = [dict(kind="review-verified", digest=pin, required=2, reviewers=approved["reviewers"]),
                           dict(kind="release" if build else "verify", artifact="image", ofuda="certificate",
                                reviewed=True, obligations=8, outcome="accepted")]
            output = "\n".join(map(json.dumps, records)).encode()
            return subprocess.CompletedProcess(command, 0, output, b"")

        for changed in (None, *files):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "gate").mkdir()
                with zipfile.ZipFile(root / "gate.zip", "w") as archive:
                    for name, data in files.items():
                        archive.writestr(name, data + b"!" if name == changed else data)
                policies, reviews = REVIEWS["operator_inputs"](root, inputs)
                args = SimpleNamespace(policies=policies, reviews=reviews, credentials=inputs, match=root,
                                       export=None, bound={}, kamotsu="kamotsu", machine=0x8664)
                with patch("subprocess.run", compiler), redirect_stdout(io.StringIO()):
                    if changed:
                        with self.assertRaisesRegex(ValueError, "differs from archived release"):
                            REVIEWS["qualify"](args, root, "gate")
                        self.assertEqual(args.bound, {})
                    else:
                        REVIEWS["qualify"](args, root, "gate")
                        self.assertEqual(args.bound, {"gate": approved})

    def test_native_suite_requires_all_interpreted_cases_without_skips(self):
        status = dict(kind="status", component="Native")
        interpreted = [dict(kind="test", name="a", mode="interpreter", passed=True),
                       dict(kind="example", name="b", mode="interpreter", passed=True),
                       dict(kind="example", name="c", mode="interpreter", passed=True)]
        native = [dict(r, mode="native", skipped=False) for r in interpreted]

        def check(records):
            return GATE["check_suite"]("mask", "\n".join(map(json.dumps, records)))

        self.assertEqual(check([*interpreted, *native, status]), 3)
        for change in (dict(skipped=True), dict(passed=False), dict(name="a"), dict(mode="interpreter")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                check([*interpreted, *native[:2], dict(native[2], **change), status])
        with self.assertRaises(ValueError):
            check([*interpreted[:2], *native[:2], status])
        for name in ("workspace", "octet", "pair"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                GATE["check_suite"](name, json.dumps(status))

    def test_sweep_launches_every_prefix_and_persists_observed_statuses_in_model_order(self):
        seen = []

        def run(command, *, cwd, input, capture_output, timeout):
            self.assertEqual(command, [cwd / "pair.exe"])
            self.assertTrue(capture_output)
            seen.append(input)
            left, right = (input + b"\x07")[:2] if input else (23, 7)
            return subprocess.CompletedProcess(command, (left - right) & 255, b"", b"")

        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.run", run), redirect_stdout(io.StringIO()):
            package = Path(tmp)
            target = package / "pair.status"
            GATE["sweep_pair"](package / "pair.exe", package, target)
            observed = target.read_bytes()
        self.assertEqual(len(observed), 65793)
        self.assertEqual(len(seen), len(set(seen)))
        self.assertEqual(len(seen), 65793)
        self.assertEqual({len(data) for data in seen}, {0, 1, 2})
        self.assertEqual(observed[0x80FF], 129)
        self.assertEqual(observed[65536], 249)
        self.assertEqual(observed[-1], 16)

    def test_native_pair_rejects_wrong_status_and_any_output(self):
        for code, out, err in [(1, b"", b""), (0, b"x", b""), (0, b"", b"x")]:
            result = subprocess.CompletedProcess([], code, out, err)
            with self.subTest(result=result), patch("subprocess.run", return_value=result), self.assertRaises(ValueError):
                GATE["pair_block"](Path("pair.exe"), Path("."), 0)


if __name__ == "__main__":
    unittest.main()
