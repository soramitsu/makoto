"""Controls for the signed cross-target Windows qualification."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import approval
import compare_targets
import compare_tests
import receipt
import release_bundle


class QualificationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for arch in receipt.MACHINES:
            for group in ("inputs", "reader", "reviewed", "provider"):
                (self.root / group / arch).mkdir(parents=True)
            self.release(arch)

    def release(self, arch, *, subject=b"subject", core="same", goals=("a", "b")):
        sources, interfaces = receipt.seal_records(receipt.specifications("mask"))
        doc = dict(artifact=arch, base=arch, codegen=arch, core=core, toolchain=dict(build=arch, kernel=arch),
                   edition="2027", sources=dict(files=sources), interfaces=interfaces,
                   obligations=[dict(goal=g, evidence=arch) for g in goals])
        payload = {"mask.exe": arch.encode(), "mask.ofuda": json.dumps(doc).encode()}
        with zipfile.ZipFile(self.root / "reviewed" / arch / "mask.zip", "w") as bundle:
            bundle.writestr("subject.json", subject)
            for name, data in payload.items():
                (self.root / "inputs" / arch / name).write_bytes(data)
                bundle.writestr(name, data)

    def check(self, *, unsigned=False, operator=False, delegated=None):
        # Test the join independently of the cryptographic and ZIP inventory checks.
        origin = {"manifest_sha256": "digest"}
        proofs = self.root / "proofs"
        with patch.object(receipt, "verify_inputs", return_value=origin) as verify, \
             patch.object(compare_targets, "proof_claims", return_value={"checked": True}) as claims, \
             patch.object(compare_targets, "reader_claims", return_value={"reviewed": False}) as readers, \
             patch.object(release_bundle, "check_group") as check, \
             patch.object(release_bundle, "GROUPS", {"reviewed": {"mask"}, "provider": set()}), \
             patch.object(release_bundle, "COUNTS", {"mask": 2}):
            result = compare_targets.qualification(self.root, "123", "2", "0" * 64, proofs=proofs, unsigned=unsigned,
                                           operator=operator, delegated=delegated)
            expected = {arch: {"unsigned": True} if unsigned else origin for arch in receipt.MACHINES}
            claims.assert_called_once_with(self.root / "inputs", proofs, expected)
            readers.assert_called_once_with(self.root / "reader", proofs, expected)
            self.assertEqual(verify.call_count, 0 if unsigned else 8)
            self.assertEqual(check.call_count, 4)
            for call in check.call_args_list:
                self.assertEqual(call.kwargs, dict(signed=not unsigned, operator=operator))
            report = json.loads(result)
            self.assertEqual(report["schema"], "makoto.windows.qualification.v3")
            self.assertEqual(report["regressions"], {"escape": {"reviewed": False}})
            self.assertEqual(report["goals"], 2)
            self.assertEqual(report["stage"], "S0")
            self.assertEqual(report["proofs"], {"checked": True})
            return report

    def test_hosted_manifest_io(self):
        reference = json.loads(Path(__file__).with_name("build_identity").joinpath("reference.json").read_bytes())
        directory = self.root / "export"
        directory.mkdir()
        for suffix in ("exe", "ofuda", "json"):
            (directory / f"demo.{suffix}").write_bytes(suffix.encode())
        commit = reference["manifest"]["commit"]
        workflow = f"{receipt.REPO}/.github/workflows/kamotsu-package-tests.yml@refs/heads/master"
        with patch.dict(receipt.os.environ, GITHUB_WORKFLOW_REF=workflow,
                        GITHUB_EVENT_NAME="push", GITHUB_SHA=commit, GITHUB_RUN_ID="123",
                        GITHUB_RUN_ATTEMPT="2", RUNNER_ENVIRONMENT="github-hosted",
                        RUNNER_OS="Windows", RUNNER_ARCH="ARM64"):
            receipt.run_checker(receipt.IDENTITY, ["create", "aarch64", directory], [])
            with self.assertRaisesRegex(ValueError, "already exists"):
                receipt.run_checker(receipt.IDENTITY, ["create", "aarch64", directory], [])
        manifest = directory / receipt.MANIFEST
        self.assertEqual(hashlib.sha256(manifest.read_bytes()).hexdigest(), reference["digest"])
        run = "https://github.com/soramitsu/makoto/actions/runs/123/attempts/2"
        cert = dict(runInvocationURI=run, buildTrigger="push")
        subject = dict(name=manifest.name, digest=dict(sha256=reference["digest"]))
        reply = dict(signature=dict(certificate=cert), statement=dict(subject=[subject]))
        with patch.object(receipt.subprocess, "check_output") as gh:
            gh.return_value = json.dumps([dict(verificationResult=reply)]).encode()
            args = directory, "aarch64", 123, 2, commit
            self.assertEqual(receipt.verify_inputs(*args)["manifest_sha256"], reference["digest"])
            command = reference["command"]
            command[3] = str(manifest.resolve())
            gh.assert_called_once_with(command)
            gh.side_effect = receipt.subprocess.CalledProcessError(1, command)
            with self.assertRaises(receipt.subprocess.CalledProcessError):
                receipt.verify_inputs(*args)
            gh.reset_mock()
            (directory / "demo.json").write_bytes(b"modified")
            with self.assertRaises(ValueError):
                receipt.verify_inputs(*args)
            (directory / "extra").mkdir()
            with self.assertRaisesRegex(ValueError, "unexpected entry"):
                receipt.verify_inputs(*args)
            gh.assert_not_called()

    def test_review_mode_is_bound(self):
        self.assertEqual(self.check()["review"], "fixture")
        approved = self.check(operator=True)
        self.assertEqual(approved["review"], "operator")
        self.assertEqual(len(approved["manifests"]), 8)
        self.assertEqual(self.check(unsigned=True)["manifests"], {})
        with self.assertRaisesRegex(ValueError, "attestation"):
            self.check(unsigned=True, operator=True)

    def test_changed_order_core_or_review(self):
        for edit in (dict(core="other"), dict(goals=("b", "a")), dict(subject=b"other")):
            self.release("aarch64", **edit)
            with self.assertRaisesRegex(ValueError, "differ across targets"):
                self.check()

    def test_delegated_review_cannot_authorize_production_or_drift(self):
        pin = approval.delegated_digest()
        self.assertEqual(self.check(delegated=pin)["review"], "delegated")
        with self.assertRaisesRegex(ValueError, "attestation"):
            self.check(unsigned=True, delegated=pin)
        with patch.object(approval, "fixture", return_value={"reviewer": "other"}), \
             self.assertRaisesRegex(ValueError, "approved scope"):
            self.check(delegated=pin)
        with patch.object(approval, "POLICIES", {"echo"}), self.assertRaisesRegex(ValueError, "approved scope"):
            self.check(delegated=pin)

    def test_machine_proof_identity(self):
        for name in ("mask.exe", "mask.ofuda"):
            self.release("aarch64")
            (self.root / "inputs/aarch64" / name).write_bytes(b"substituted")
            with self.assertRaisesRegex(ValueError, "machine proof"):
                self.check()

    def test_specifications_match_the_checkout_even_if_both_releases_agree(self):
        files = receipt.specifications("mask")
        self.assertEqual(self.check()["entries"]["mask"]["specifications"],
                         {path: receipt.digest("source", raw) for path, raw in files.items()})
        with patch.object(receipt, "specifications", return_value={path: raw + b"\n" for path, raw in files.items()}), \
             self.assertRaisesRegex(ValueError, "sealed specifications"):
            self.check()

    def test_proofs_required_to_issue_or_verify(self):
        for action in ("--output", "--verify"):
            args = ["compare_targets.py", "--qualify", "--inputs", ".", "--run-id", "123", "--attempt", "1", "--commit", "a" * 40,
                    action, compare_targets.REPORT]
            with patch.object(sys, "argv", args), contextlib.redirect_stderr(io.StringIO()) as err, \
                 self.assertRaises(SystemExit):
                compare_targets.main()
            self.assertIn("--proofs", err.getvalue().splitlines()[-1])


class ProofClaimTests(unittest.TestCase):
    def test_unreviewed_reader_requires_identical_core_and_ordered_goals(self):
        origins = {arch: {"unsigned": True} for arch in receipt.MACHINES}
        report = {"entries": {"octet": {"toolchain": "build"}}}
        self.enterContext(patch.object(compare_targets, "read_report", return_value=(report, "digest")))
        check = self.enterContext(patch.object(compare_targets.refine, "check_reader_archive"))
        for raw, goals in ((b"same", ["b", "a"]), (b"different", ["a", "b"])):
            check.side_effect = [(b"same", ["a", "b"], "left"), (raw, goals, "right")]
            with self.assertRaisesRegex(ValueError, "differ across targets"):
                compare_targets.reader_claims(Path("inputs"), Path("proofs"), origins)
        check.side_effect = [(b"same", ["a", "b"], digest) for digest in ("left", "right")]
        claim = compare_targets.reader_claims(Path("inputs"), Path("proofs"), origins)
        self.assertIs(claim["reviewed"], False)
        self.assertEqual(claim["reports_sha256"], {"x86_64": "left", "aarch64": "right"})

    def archive(self, arch, root):
        # Reuse the comparison suite's complete synthetic theorem and module inventories.
        schedules = {}
        for parent, kind, report in compare_tests.ComparisonTests().schedule_reports():
            schedules[kind] = report
        parent.update(architecture=arch, provenance=compare_tests.report(arch, signed=True)["provenance"])
        chunks = schedules["writes"]["entries"]["mask"]["chunks"]
        for chunk in chunks:
            chunk[-1] = 10
        parent["entries"]["mask"]["stdout_hex"] = b"".join(map(bytes, chunks)).hex()
        for kind, report in {"entries": parent, **schedules}.items():
            directory = root if kind == "entries" else root / kind
            directory.mkdir(parents=True)
            (directory / "lean-toolchain").write_bytes(
                (compare_targets.refine.ROOT / "formal/lean/lean-toolchain").read_bytes())
            for filename, data in compare_tests.sources(kind, report["entries"]).items():
                (directory / filename).write_bytes(data)
            if kind != "entries":
                digest = hashlib.sha256((root / "results.json").read_bytes()).hexdigest()
                report.update(architecture=arch, report_sha256=digest)
            (directory / "results.json").write_bytes(receipt.encoded(report))
        return parent["provenance"]

    def test_proof_archive_binding(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        proofs = root / "proofs"
        origins = {arch: self.archive(arch, proofs / arch) for arch in receipt.MACHINES}
        # The comparison suite exercises reconstruction of the PE and Core terms.
        for name in ("check_bindings", "check_statuses", "check_entries", "check_controls", "check_core"):
            self.enterContext(patch.object(compare_targets, name))
        self.enterContext(patch.object(compare_targets.refine, "check_inventory"))
        for arch in origins:
            (proofs / arch / "pair.status").touch()

        def claims():
            return compare_targets.proof_claims(root / "inputs", proofs, origins)

        with patch.dict(release_bundle.COUNTS, pair=19), self.assertRaisesRegex(ValueError, "inventory"):
            claims()
        actual = claims()
        for arch in origins:
            paths = {kind: proofs / arch / kind / "results.json" for kind in ("writes", "diagnostics")}
            paths["entries"] = proofs / arch / "results.json"
            self.assertEqual(actual[arch]["reports_sha256"],
                             {kind: hashlib.sha256(path.read_bytes()).hexdigest() for kind, path in paths.items()})
            theorems = actual[arch]["theorems"]
            self.assertEqual(theorems["entries"]["read_theorems"]["pair"], "pair_read_entry")
            for kind in ("writes", "diagnostics"):
                self.assertEqual(theorems[kind]["contract_theorems"],
                                 compare_targets.core_link.contract_theorems(kind == "writes"))
            with patch.dict(origins[arch], manifest_sha256="0" * 64), self.assertRaisesRegex(ValueError, "producer"):
                claims()

        directory = proofs / "aarch64" / "diagnostics"
        path = directory / "results.json"
        raw = path.read_bytes()
        path.write_bytes(raw + b"\n")
        self.assertNotEqual(claims(), actual)
        report = json.loads(raw)
        for field, value in (("contract_theorems", {"pair": "pair_core"}), ("report_sha256", "0" * 64),
                             ("extra_theorems", {})):
            path.write_bytes(receipt.encoded(dict(report, **{field: value})))
            with self.subTest(field=field), self.assertRaises(ValueError):
                claims()
        path.write_bytes(raw[:-1] + b',"contract_theorems":{}}')
        with self.assertRaisesRegex(ValueError, "duplicate"):
            claims()
        path.write_bytes(raw)
        (directory / "SourceContracts.lean").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "proof sources"):
            claims()
