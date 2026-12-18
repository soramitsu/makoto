"""Exercise the input inventory and the policy applied after gh signature verification."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import provenance


COMMIT = "0123456789abcdef" * 4
RUN = "https://github.com/soramitsu/makoto/actions/runs/123/attempts/2"


class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        for suffix in ("exe", "ofuda", "json"):
            (self.directory / f"demo.{suffix}").write_bytes(suffix.encode())
        env = dict(GITHUB_WORKFLOW_REF=provenance.WORKFLOW, GITHUB_EVENT_NAME="push", GITHUB_SHA=COMMIT,
                   GITHUB_RUN_ID="123", GITHUB_RUN_ATTEMPT="2", RUNNER_ENVIRONMENT="github-hosted",
                   RUNNER_OS="Windows", RUNNER_ARCH="ARM64")
        with patch.dict(os.environ, env):
            provenance.create(self.directory, "aarch64")
        self.path = self.directory / provenance.MANIFEST
        self.digest = hashlib.sha256(self.path.read_bytes()).hexdigest()

    def result(self, run=RUN, event="push"):
        cert = dict(runInvocationURI=run, buildTrigger=event)
        subject = dict(name="provenance.json", digest=dict(sha256=self.digest))
        verified = dict(signature=dict(certificate=cert), statement=dict(subject=[subject]))
        return json.dumps([dict(verificationResult=verified)]).encode()

    def verify(self):
        return provenance.verify(self.directory, "aarch64", 123, 2, COMMIT)

    def test_only_full_git_object_ids(self):
        for commit in (COMMIT[:40], COMMIT):
            self.assertEqual(provenance.identity("aarch64", 123, 2, commit)["commit"], commit)
        for invalid in (COMMIT[:39], COMMIT[:41], COMMIT[:63], COMMIT + "0",
                        COMMIT[:-1] + "g", COMMIT.upper()):
            with self.subTest(commit=invalid), self.assertRaises(ValueError):
                provenance.identity("aarch64", 123, 2, invalid)

    @patch("provenance.subprocess.check_output")
    def test_fresh_verification_and_exact_run(self, gh):
        gh.return_value = self.result()
        self.assertEqual(json.loads(self.path.read_bytes())["commit"], COMMIT)
        self.assertEqual(self.verify()["manifest_sha256"], self.digest)
        command, = gh.call_args.args
        self.assertEqual(command[:3], ["gh", "attestation", "verify"])
        self.assertIn("--deny-self-hosted-runners", command)
        for flag, value in [("--repo", "soramitsu/makoto"), ("--source-ref", "refs/heads/master"),
                            ("--cert-identity", "https://github.com/" + provenance.WORKFLOW),
                            ("--source-digest", COMMIT), ("--signer-digest", COMMIT)]:
            self.assertEqual(command[command.index(flag) + 1], value)
        for result in (self.result(run=RUN[:-1] + "1"), self.result(event="pull_request"), b"[]"):
            gh.return_value = result
            with self.assertRaises(ValueError):
                self.verify()
        gh.side_effect = subprocess.CalledProcessError(1, command)
        with self.assertRaises(subprocess.CalledProcessError):
            self.verify()

    @patch("provenance.subprocess.check_output")
    def test_final_report_has_a_distinct_subject(self, gh):
        path = self.directory / "windows-qualification.json"
        body = self.path.read_bytes()
        path.write_bytes(body)
        gh.return_value = self.result()
        with self.assertRaises(ValueError):
            provenance.verify_attestation(path, body, 123, 2, COMMIT)
        gh.return_value = self.result().replace(b"provenance.json", path.name.encode())
        self.assertEqual(provenance.verify_attestation(path, body, 123, 2, COMMIT), self.digest)
        with self.assertRaises(ValueError):
            provenance.verify_attestation(path, body + b"!", 123, 2, COMMIT)

    @patch("provenance.subprocess.check_output")
    def test_changed_bytes_even_with_rebuilt_manifest(self, gh):
        gh.return_value = self.result()
        for suffix in ("exe", "ofuda", "json"):
            path = self.directory / f"demo.{suffix}"
            path.write_bytes(b"modified")
            with self.assertRaises(ValueError):
                self.verify()
            build = provenance.identity("aarch64", 123, 2, COMMIT)
            self.path.write_bytes(provenance.manifest(self.directory, build))
            with self.assertRaises(ValueError):
                self.verify()
            path.write_bytes(suffix.encode())
            self.path.write_bytes(provenance.manifest(self.directory, build))

    @patch("provenance.subprocess.check_output")
    def test_substituted_architecture_or_source(self, gh):
        for build in [("x86_64", 123, 2, COMMIT), ("aarch64", 123, 2, COMMIT[:40]),
                      ("aarch64", 123, 2, COMMIT[:-1] + "0")]:
            with self.assertRaises(ValueError):
                provenance.verify(self.directory, *build)
        (self.directory / "demo.exe").unlink()
        with self.assertRaises(ValueError):
            self.verify()
        gh.assert_not_called()


if __name__ == "__main__":
    unittest.main()
