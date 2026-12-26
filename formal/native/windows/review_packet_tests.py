"""Offline controls for the specification packet and operator trust boundary."""

import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import approval
import receipt
import release_bundle
import review_packet as packet


class ReviewPacketTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.specs = packet.specifications()

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())) / "packet"
        self.files = {"index.json": b"{}\n", "echo/subject.json": b'{"package":"echo"}',
                      "echo/src/lines.spec.mkt": self.specs["echo"]["src/lines.spec.mkt"]}

    def test_specs_include_generated_files_and_linked_lines(self):
        self.assertEqual(self.specs.keys(), release_bundle.COUNTS.keys())
        self.assertEqual(set(self.specs["echo"]), {"src/lines.spec.mkt", "src/echo.spec.mkt", "src/main.spec.mkt"})
        self.assertIn(b"ensures result == (byte == 37)", self.specs["files"]["src/main.spec.mkt"])
        self.assertEqual({approval.policy_name(name) for name in self.specs}, approval.POLICIES)

    def test_reviewed_interfaces_bind_the_text_even_after_editing_source_digests(self):
        files = self.specs["echo"]
        sources, interfaces = receipt.seal_records(files)
        doc = dict(sources=dict(files=sources), interfaces=interfaces)
        subject = json.dumps(dict(package="echo", edition="2027", interfaces=interfaces)).encode()
        record = packet.entry("echo", subject, doc, files)
        self.assertEqual(record["digest"], receipt.digest("review", subject))
        self.assertEqual(record["policy"], "echo")
        self.assertEqual(record["specifications"], {p: receipt.digest("source", b) for p, b in files.items()})
        for name in files:
            changed = {**files, name: files[name] + b"\n"}
            forged, _ = receipt.seal_records(changed)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "sealed review"):
                packet.entry("echo", subject, dict(doc, sources=dict(files=forged)), changed)
        with self.assertRaisesRegex(ValueError, "sealed review"):
            packet.entry("gate", subject, doc, files)
        with self.assertRaisesRegex(ValueError, "sealed review"):
            packet.entry("echo", subject, dict(doc, sources=dict(files=sources[:-1])), files)

    def test_export_requires_fresh_directory_and_check_compares_all_bytes(self):
        packet.export(self.root, self.files)
        packet.compare(self.root, self.files)
        with self.assertRaises(FileExistsError):
            packet.export(self.root, self.files)
        for path, original in self.files.items():
            item = self.root / path
            item.write_bytes(original + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "differs"):
                packet.compare(self.root, self.files)
            item.unlink()
            with self.assertRaisesRegex(ValueError, "inventory"):
                packet.compare(self.root, self.files)
            item.write_bytes(original)
        (self.root / "echo/policy.toml").write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "inventory"):
            packet.check(self.root, self.files)

    def test_absent_inputs_and_repository_fixture_authorities_are_refused(self):
        packet.export(self.root, self.files)
        env = dict(MAKOTO_WINDOWS_POLICIES="", MAKOTO_WINDOWS_SIGNATURES="")
        with patch.dict(os.environ, env), self.assertRaisesRegex(ValueError, "independent"):
            packet.check(self.root, self.files)
        policies = {p.stem: p.read_text(encoding="utf-8") for p in (approval.REVIEWS / "policies").glob("*.toml")}
        signatures = {}
        for provider in (False, True):
            fixture = approval.fixture(provider)
            for item in fixture["approvals"].values():
                signatures[item["digest"]] = {fixture["reviewer"]: item["signature"]}
        env = dict(MAKOTO_WINDOWS_POLICIES=json.dumps(policies), MAKOTO_WINDOWS_SIGNATURES=json.dumps(signatures))
        with patch.dict(os.environ, env), self.assertRaisesRegex(ValueError, "fixture"):
            packet.check(self.root, self.files)
        self.assertFalse((self.root / approval.MARKER).exists())

    def test_empty_archive_directory_cannot_create_a_packet(self):
        self.root.mkdir()
        with self.assertRaisesRegex(ValueError, "release inventory"):
            packet.collect("x86_64", self.root, self.root)
