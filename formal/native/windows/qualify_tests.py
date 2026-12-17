"""Controls for the signed cross-target Windows qualification."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import approval
import provenance
import qualify
import release_bundle


class QualificationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for arch in provenance.RUNNERS:
            for group in ("inputs", "reviewed", "provider"):
                (self.root / group / arch).mkdir(parents=True)
            self.release(arch)

    def release(self, arch, *, subject=b"subject", core="same", goals=("a", "b")):
        doc = dict(artifact=arch, base=arch, codegen=arch, core=core, toolchain=dict(build=arch, kernel=arch),
                   obligations=[dict(goal=g, evidence=arch) for g in goals])
        payload = {"mask.exe": arch.encode(), "mask.ofuda": json.dumps(doc).encode()}
        with zipfile.ZipFile(self.root / "reviewed" / arch / "mask.zip", "w") as bundle:
            bundle.writestr("subject.json", subject)
            for name, data in payload.items():
                (self.root / "inputs" / arch / name).write_bytes(data)
                bundle.writestr(name, data)

    def check(self, *, unsigned=False, operator=False, delegated=None):
        # Test the join independently of the cryptographic and ZIP inventory checks.
        with patch.object(provenance, "verify", return_value={"manifest_sha256": "digest"}) as verify, \
             patch.object(release_bundle, "check_group") as check, \
             patch.object(release_bundle, "GROUPS", {"reviewed": {"mask"}, "provider": set()}), \
             patch.object(release_bundle, "COUNTS", {"mask": 2}):
            result = qualify.qualification(self.root, "123", "2", "0" * 64, unsigned=unsigned,
                                           operator=operator, delegated=delegated)
            self.assertEqual(verify.call_count, 0 if unsigned else 6)
            self.assertEqual(check.call_count, 4)
            for call in check.call_args_list:
                self.assertEqual(call.kwargs, dict(signed=not unsigned, operator=operator))
            return json.loads(result)

    def test_review_mode_is_bound(self):
        self.assertEqual(self.check()["review"], "fixture")
        approved = self.check(operator=True)
        self.assertEqual(approved["review"], "operator")
        self.assertEqual(len(approved["manifests"]), 6)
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
