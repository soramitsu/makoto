"""Exercise independent specification reviews using fresh, in-memory keys."""

import hashlib
import json
import os
import unittest
from unittest.mock import patch

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

import approval
import receipt


def reviewer():
    signer = Ed25519PrivateKey.generate()
    return signer.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex(), signer


def policy(keys, threshold=1):
    reviewers = json.dumps(["ed25519:" + key for key in keys])
    return f"[specification]\nreview_attestations = {threshold}\nreviewers = {reviewers}\n"


def credentials(subjects):
    reviewers = dict(reviewer() for _ in range(2))
    policies = {name: policy(reviewers, 2) + f"# {name}\n" for name in approval.POLICIES}
    groups = {}
    for data in subjects:
        pin = receipt.digest("review", data)[7:]
        groups[pin] = {key: signer.sign(data).hex() for key, signer in reviewers.items()}
    return policies, groups


def environment(policies, groups):
    return dict(MAKOTO_WINDOWS_POLICIES=json.dumps(policies), MAKOTO_WINDOWS_SIGNATURES=json.dumps(groups))


class ApprovalTests(unittest.TestCase):
    def test_quorum_requires_distinct_trusted_signatures_of_the_exact_subject(self):
        subject = b'{"package":"echo"}'
        policies, groups = credentials([subject])
        digest = receipt.digest("review", subject)
        signatures = groups[digest[7:]]
        first, second = signatures
        other, outsider = reviewer()
        with patch.dict(os.environ, environment(policies, groups)):
            inputs = approval.operator_inputs()
        for name, policy_name in (("echo", "echo"), ("workspace", "console"), ("tls", "tls")):
            self.assertEqual(approval.record(name, subject, inputs), dict(
                subject=digest, required=2, reviewers=sorted(signatures),
                policy_sha256=hashlib.sha256(policies[policy_name].encode()).hexdigest()))
        with self.assertRaisesRegex(ValueError, "quorum"):
            approval.record("echo", subject + b" ", inputs)
        for bad in ({first: signatures[first]},
                    {first: signatures[first], other: outsider.sign(subject).hex()}):
            with self.subTest(keys=list(bad)), self.assertRaisesRegex(ValueError, "quorum"):
                approval.check_signatures(subject, policies["echo"], bad, operator=True)
        for data, bad in ((subject + b" ", signatures),
                          (subject, {first: signatures[first], second: signatures[first]})):
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, "invalid signature"):
                approval.check_signatures(data, policies["echo"], bad, operator=True)

    def test_threshold_and_fixture_keys_cannot_be_bypassed(self):
        key, _ = reviewer()
        for bad in (policy([key], 0), policy([key], "true"), policy([key], 2),
                    policy([key, key], 2), policy([key[:-1]]), 'specification = "none"'):
            with self.subTest(text=bad), self.assertRaises(ValueError):
                approval.trusted(bad, operator=True)
        for provider in (False, True):
            fixture = approval.fixture(provider)["reviewer"]
            self.assertEqual(approval.trusted(policy([fixture]), operator=False), (1, {fixture}))
            with self.subTest(provider=provider), self.assertRaisesRegex(ValueError, "fixture"):
                approval.trusted(policy([key, fixture]), operator=True)

    def test_input_rejects_missing_policies_and_duplicate_json_members(self):
        policies, groups = credentials([b"example"])
        partial = {name: text for name, text in policies.items() if name != "crypto"}
        for bad in (environment(partial, groups), environment({**policies, "../extra": ""}, groups),
                    environment(policies, {}), environment({**policies, "gate": None}, groups)):
            with patch.dict(os.environ, bad), self.assertRaises(ValueError):
                approval.operator_inputs()
        for field in ("MAKOTO_WINDOWS_SIGNATURES", "MAKOTO_WINDOWS_POLICIES"):
            valid = environment(policies, groups)
            for value in ("", "{" + valid[field][1:-1] + "," + valid[field][1:]):
                with patch.dict(os.environ, {**valid, field: value}), self.assertRaises(ValueError):
                    approval.operator_inputs()
