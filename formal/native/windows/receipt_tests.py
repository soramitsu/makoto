"""Compare sealed source text with the exact source and interface inventories in an Ofuda."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import receipt


class ReceiptSealTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.here = self.root / "formal/native/windows"
        self.enterContext(patch.object(receipt, "__file__", str(self.here / "receipt.py")))
        self.src = self.root / "examples/codec/src"
        self.src.mkdir(parents=True)
        self.files = {"src/wire.spec.mkt": b"// wire\n", "src/codec.spec.mkt": b"// codec\n\n"}
        for path, data in self.files.items():
            (self.src / Path(path).name).write_bytes(data)
        (self.src / "codec.mkt").write_bytes(b"// implementation\n")
        self.sources = []
        self.interfaces = []
        for module in ("codec", "wire"):
            path = "src/" + module + ".spec.mkt"
            source = "sha256:" + hashlib.sha256(b"makoto.source.v1\0" + self.files[path]).hexdigest()
            body = b'{"edition":"2027","spec":"' + source.encode() + b'","uses":[]}'
            seal = "sha256:" + hashlib.sha256(b"makoto.interface.v1\0" + body).hexdigest()
            self.sources.append(dict(path=path, role="spec", digest=source))
            self.interfaces.append(dict(module=module, digest=seal))
        self.doc = dict(edition="2027", sources=dict(files=self.sources), interfaces=self.interfaces)

    def test_both_seals_use_exact_text_and_module_order(self):
        self.assertEqual(receipt.specifications("codec"), self.files)
        self.assertEqual(receipt.seal_records(self.files), (self.sources, self.interfaces))
        module = dict(path="src/codec.mkt", role="module", digest="body")
        receipt.check_seals("codec", {**self.doc, "sources": dict(files=[module, *self.sources])})
        path = self.here / "fixtures/pair/src/main.spec.mkt"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"// boundary\r\n")
        self.assertEqual(receipt.specifications("pair"), {"src/main.spec.mkt": b"// boundary\r\n"})

    def test_missing_invalid_or_stale_specification_file(self):
        first = self.src / "codec.spec.mkt"
        for data in (b"// codec\n", b"// codec\r\n\r\n", b"// changed\n\n", b""):
            first.write_bytes(data)
            with self.subTest(data=data), self.assertRaisesRegex(ValueError, "sealed specifications"):
                receipt.check_seals("codec", self.doc)
        first.unlink()
        with self.assertRaisesRegex(ValueError, "sealed specifications"):
            receipt.check_seals("codec", self.doc)
        (self.src / "wire.spec.mkt").unlink()
        with self.assertRaisesRegex(ValueError, "missing or invalid"):
            receipt.check_seals("codec", self.doc)
        first.mkdir()
        with self.assertRaisesRegex(ValueError, "missing or invalid"):
            receipt.check_seals("codec", self.doc)

    def test_missing_duplicate_reordered_or_substituted_seals(self):
        for field, records in (("sources", self.sources), ("interfaces", self.interfaces)):
            a, b = records
            invalid = [[], [a], [b], [a, a], [a, b, b], [b, a],
                       [dict(a, digest=b["digest"]), b], [a, dict(b, extra=True)]]
            if field == "sources":
                invalid.extend(([dict(a, role="module"), b], [a, dict(b, path="src/wire.mkt")],
                                [a, b, dict(a, path="src/other.mkt")],
                                [a, b, dict(b, role="module")], [a, {"role": "module"}],
                                [a, dict(b, role="module", path=None)]))
            else:
                invalid.extend(([dict(a, module="wire"), b], [a, dict(b, module="codec")]))
            for changed in invalid:
                value = dict(files=changed) if field == "sources" else changed
                with self.subTest(field=field, changed=changed), self.assertRaisesRegex(ValueError, "sealed"):
                    receipt.check_seals("codec", {**self.doc, field: value})

    def test_missing_headers_and_wrong_edition(self):
        for field in self.doc:
            incomplete = {key: value for key, value in self.doc.items() if key != field}
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "sealed"):
                receipt.check_seals("codec", incomplete)
        for changed in (dict(edition=2027), dict(edition="2026"), dict(sources={}),
                        dict(sources=None), dict(sources={"files": None}), dict(interfaces=None)):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "sealed"):
                receipt.check_seals("codec", {**self.doc, **changed})

    def test_bind_rejects_resealed_source_from_another_checkout(self):
        image = b"test image"
        artifact = receipt.digest("artifact", image)
        manifest = dict(stage="S0", package_policy=dict(verdict="pass"), package=dict(kind="bin", name="codec"),
                        entry_points=["main::main"], core="core", assumptions=[],
                        environment=["E-HW", "E-OS", "E-STACK", "E-IO", "E-CC"],
                        toolchain=dict(saniwa_profile="makoto-linear/3", build="build"),
                        codegen=dict(evidence_kind="trusted-native-rebuild", reproducible=True,
                                     target="aarch64-pc-windows-msvc", recipe=dict(id="cc-windows-arm64/1")),
                        artifact=dict(digest=artifact, size=len(image)),
                        obligations=[dict(status="proved", axioms=[])],
                        summary=dict(total=1, proved=1, assumed=0, open=0))

        def bind(sources, interfaces):
            raw = json.dumps(dict(manifest, edition="2027", sources=dict(files=sources),
                                  interfaces=interfaces)).encode()
            verdict = dict(schema="makoto.kamotsu.message.v0", kind="verify", outcome="accepted",
                           reviewed=False, policy=receipt.STRICT, artifact=artifact, ofuda=receipt.digest("ofuda", raw))
            return receipt.bind("codec", 1, "aarch64", image, raw, verdict)

        self.assertEqual(bind(self.sources, self.interfaces), ("core", "build"))
        stale = {**self.files, "src/wire.spec.mkt": b"// another checkout\n"}
        sources, interfaces = receipt.seal_records(stale)
        for records in ((sources, self.interfaces), (self.sources, interfaces), (sources, interfaces)):
            with self.subTest(records=records), self.assertRaisesRegex(ValueError, "sealed specifications"):
                bind(*records)


if __name__ == "__main__":
    unittest.main()
