"""Archive checks run on Windows producers and independent Linux consumers."""

import io
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

import receipt
import release_bundle as bundle


class ReleaseBundleTests(unittest.TestCase):
    def fixture(self):
        image = b"synthetic image"
        artifact = receipt.digest("artifact", image)
        evidence = receipt.digest("evidence", b"proof")
        manifest = {
            "package": {"name": "crypto", "kind": "bin"}, "stage": "S0",
            "artifact": {"digest": artifact, "size": len(image)},
            "package_policy": {"verdict": "pass"}, "assumptions": [],
            "codegen": {"recipe": {"id": "cc-windows-arm64/3"}, "reproducible": True,
                        "target": "aarch64-pc-windows-msvc"},
            "obligations": [{"status": "proved", "evidence": evidence, "axioms": []}],
            "summary": {"total": 1, "proved": 1, "assumed": 0, "open": 0},
            "runtime": {"components": [{"id": "windows-static-crypto/1",
                                        "digest": receipt.digest("tool", b"inputs")}]},
        }
        raw = json.dumps(manifest).encode()
        verdict = dict(outcome="accepted", reviewed=False, ofuda=receipt.digest("ofuda", raw),
                       artifact=artifact)
        return {"crypto.exe": image, "crypto.ofuda": raw, "crypto.evidence/" + evidence[7:]: b"proof",
                "verify.json": json.dumps(verdict).encode(), "provider.lock": b"inputs", "Kamotsu.lock": b"lock"}

    def check(self, files, arch="aarch64"):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as archive:
            for name, payload in files.items():
                archive.writestr(name, payload)
        with zipfile.ZipFile(data) as archive:
            return bundle.check_release(archive, arch, "crypto")

    def test_require_matching_architecture_verdict_provider_and_every_witness(self):
        files = self.fixture()
        self.assertEqual(self.check(files), 1)
        with self.assertRaisesRegex(ValueError, "unexpected release"):
            self.check(files, "x86_64")
        for name in ("crypto.exe", "crypto.ofuda", "provider.lock", "../extra",
                     next(n for n in files if n.startswith("crypto.evidence/"))):
            with self.subTest(name=name), self.assertRaises(ValueError):
                suffix = b" " if name == "crypto.ofuda" else b"!"
                self.check({**files, name: files.get(name, b"") + suffix})
        for change in (dict(reviewed=True), dict(outcome="refused")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "verification record"):
                changed = {**json.loads(files["verify.json"]), **change}
                self.check({**files, "verify.json": json.dumps(changed).encode()})

    def test_groups_do_not_overlap_or_admit_partial_uploads(self):
        self.assertTrue(bundle.GROUPS["provider"].isdisjoint(bundle.GROUPS["reviewed"]))
        self.assertEqual(len(bundle.GROUPS["reviewed"]), 13)
        with tempfile.TemporaryDirectory() as tmp:
            for group in bundle.GROUPS:
                with self.subTest(group=group), self.assertRaisesRegex(ValueError, "wrong release inventory"):
                    bundle.check_group(Path(tmp), "x86_64", group, signed=True)
