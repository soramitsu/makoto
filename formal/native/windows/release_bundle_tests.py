"""Archive checks run on Windows producers and independent Linux consumers."""

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

import approval
from approval_tests import credentials, environment, policy, reviewer
import receipt
import release_bundle as bundle


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def pack(files):
    data = io.BytesIO()
    with zipfile.ZipFile(data, "w") as archive:
        for name, payload in files.items():
            archive.writestr(name, payload)
    return data.getvalue()


def update_release(files, **fields):
    """Exercise the inner checks even if an altered Ofuda has a fresh outer pin."""
    raw = encode({**json.loads(files["crypto.ofuda"]), **fields})
    verdict = dict(json.loads(files["verify.json"]), ofuda=receipt.digest("ofuda", raw))
    return {**files, "crypto.ofuda": raw, "verify.json": encode(verdict)}


class ReleaseBundleTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        # Trust only ephemeral fixture keys in this isolated review directory.
        (self.root / "policies").mkdir()
        self.enterContext(patch.object(approval, "REVIEWS", self.root))
        self.enterContext(patch.object(bundle, "REVIEWS", self.root))
        self.signers = {}
        for filename in ("signatures.json", "provider-signatures.json"):
            key, self.signers[filename] = reviewer()
            (self.root / filename).write_bytes(encode(dict(reviewer=key, approvals={})))
        pins = [f"{name} {receipt.digest('tool', (bundle.WINDOWS / name).read_bytes())}"
                for name in ("tls.c", "tls.h")]
        self.provider = "\n".join(["makoto.windows-provider.v1", "aarch64-pc-windows-msvc",
                                    *pins, "lib/tls.obj " + receipt.digest("tool", b"object")]).encode()

    def fixture(self, name="crypto"):
        provider = name in bundle.PROVIDER
        filename = "provider-signatures.json" if provider else "signatures.json"
        fixture = approval.fixture(provider)
        key = fixture["reviewer"]
        text = policy([key])
        (self.root / "policies" / (approval.policy_name(name) + ".toml")).write_bytes(text.encode())
        review = dict(schema="makoto.specification-review.v1", kind="bin", package=name, language="0.2.0",
                      edition="0.1", interfaces=[dict(module="main", digest=receipt.digest("interface", b"api"))],
                      policy=receipt.digest("policy", name.encode()), grants=["io"], dependencies=[])
        subject = encode(review)
        signature = self.signers[filename].sign(subject)
        fixture["approvals"][name] = dict(digest=receipt.digest("review", subject)[7:], signature=signature.hex())
        (self.root / filename).write_bytes(encode(fixture))
        image = b"synthetic image"
        artifact = receipt.digest("artifact", image)
        files = {name + ".exe": image, "subject.json": subject, f"reviews/{key}.sig": signature}
        chain = dict(build="build-id", kernel="kernel-id", prelude="prelude-id", proof_library="library-id",
                     portfolio="test", ukehi_rules="rules", saniwa_profile="makoto-linear/3")
        lock = ['lock = 1', '[toolchain]', 'makoto = "0.1.0"', *(f'{k} = "{v}"' for k, v in chain.items())]
        count = bundle.COUNTS[name]
        goals = []
        for index in range(count):
            proof = f"proof {index}".encode()
            evidence = receipt.digest("evidence", proof)
            files[f"{name}.evidence/{evidence[7:]}"] = proof
            goals.append(dict(id=f"id-{index}", goal=f"goal-{index}", status="proved", evidence=evidence, axioms=[]))
            lock.extend(['[[obligation]]', f'id = "id-{index}"', f'goal = "goal-{index}"', 'proof = "portfolio/test"'])
        files["Kamotsu.lock"] = "\n".join(lock).encode()
        recipe = {"crypto": "3", "tls": "3", "gate": "2", "octet": "1"}[name]
        manifest = {
            "package": {"name": name, "kind": "bin"}, "stage": "S0", "entry_points": ["main::main"],
            "artifact": {"digest": artifact, "size": len(image)}, "edition": review["edition"],
            "toolchain": dict(chain, makoto=review["language"]), "interfaces": review["interfaces"],
            "package_policy": {"verdict": "pass", "digest": review["policy"]}, "assumptions": [],
            "capabilities": {"granted": review["grants"]},
            "codegen": {"recipe": {"id": "cc-windows-arm64/" + recipe}, "reproducible": True,
                        "evidence_kind": "trusted-native-rebuild", "target": "aarch64-pc-windows-msvc"},
            "obligations": goals, "summary": dict(total=count, proved=count, assumed=0, open=0),
        }
        if provider:
            files["provider.lock"] = self.provider
            manifest["runtime"] = {"components": [dict(id="windows-static-crypto/1",
                                                       digest=receipt.digest("tool", self.provider))]}
        raw = files[name + ".ofuda"] = encode(manifest)
        files["verify.json"] = encode(dict(schema="makoto.kamotsu.message.v0", kind="verify", outcome="accepted",
                                          reviewed=True, ofuda=receipt.digest("ofuda", raw), artifact=artifact))
        return files

    def check(self, files, arch="aarch64", name="crypto"):
        with zipfile.ZipFile(io.BytesIO(pack(files))) as archive:
            return bundle.check_release(archive, arch, name)

    def test_export_round_trip_and_duplicate_member(self):
        files = self.fixture("gate")
        package = self.root / "gate"
        generation = package / "generation"
        signatures = self.root / "reviews"
        for name, content in files.items():
            if name in ("subject.json", "verify.json"):
                continue
            if name.startswith("reviews/"):
                path = self.root / name
            else:
                path = (package if name == "Kamotsu.lock" else generation) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        bundle.export(self.root, package, generation, json.loads(files["verify.json"]),
                      review=(files["subject.json"], signatures))
        path = self.root / "gate.zip"
        with zipfile.ZipFile(path) as archive:
            self.assertEqual(bundle.check_release(archive, "aarch64", "gate"), 8)
        with zipfile.ZipFile(path, "a") as archive, self.assertWarns(UserWarning):
            archive.writestr("gate.exe", files["gate.exe"])
        with zipfile.ZipFile(path) as archive, self.assertRaisesRegex(ValueError, "duplicated"):
            bundle.check_release(archive, "aarch64", "gate")

    def test_require_matching_architecture_verdict_provider_and_every_witness(self):
        files = self.fixture()
        self.assertEqual(self.check(files), 43)
        self.assertEqual(self.check(self.fixture("gate"), name="gate"), 8)
        self.assertEqual(self.check(self.fixture("octet"), name="octet"), 11)
        with self.assertRaisesRegex(ValueError, "unexpected release"):
            self.check(files, "x86_64")
        for name in ("crypto.exe", "crypto.ofuda", "provider.lock", "subject.json", "../extra",
                     next(n for n in files if n.startswith("reviews/")),
                     next(n for n in files if n.startswith("crypto.evidence/"))):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.check({**files, name: files.get(name, b"") + b" "})
        for change in (dict(reviewed=False), dict(reviewed=1), dict(outcome="refused"), dict(kind="release"),
                       dict(schema="old")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "verification record"):
                changed = {**json.loads(files["verify.json"]), **change}
                self.check({**files, "verify.json": encode(changed)})

    def test_tls_requires_both_server_paths(self):
        # An internally consistent archive from before the separate
        # no-client-auth call lacks the six obligations for that branch.
        with patch.dict(bundle.COUNTS, tls=113):
            old = self.fixture("tls")
        with self.assertRaisesRegex(ValueError, "proof coverage"):
            self.check(old, name="tls")
        self.assertEqual(self.check(self.fixture("tls"), name="tls"), 119)

    def test_lock_pins_toolchain_and_each_obligation_and_portfolio(self):
        files = self.fixture()
        for old, new in ((b"lock = 1", b"lock = true"), (b"0.1.0", b"0.2.0"), (b"build-id", b"other"),
                         (b"id-0", b"id-1"), (b"goal-1", b"other"), (b"portfolio/test", b"portfolio/other")):
            lock = files["Kamotsu.lock"].replace(old, new, 1)
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "locked"):
                self.check({**files, "Kamotsu.lock": lock})

    def test_inner_release_and_approval_checks_after_recomputing_the_ofuda_pin(self):
        files = self.fixture()
        doc = json.loads(files["crypto.ofuda"])
        for field, value in (("assumptions", ["unchecked"]), ("entry_points", ["main::other"]),
                             ("artifact", dict(doc["artifact"], size=float(len(files["crypto.exe"])))),
                             ("interfaces", []), ("edition", "other"), ("capabilities", dict(granted=["env"])),
                             ("toolchain", dict(doc["toolchain"], makoto="0.1.0")),
                             ("package_policy", dict(doc["package_policy"], digest="other")),
                             ("codegen", dict(doc["codegen"], evidence_kind="other")),
                             ("summary", dict(doc["summary"], assumed=False))):
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check(update_release(files, **{field: value}))
        goals = doc["obligations"]
        for change in (dict(status="open"), dict(axioms=["unknown"])):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "unproved"):
                self.check(update_release(files, obligations=[*goals[:-1], dict(goals[-1], **change)]))
        # Truncating both the summary and the obligations cannot change the release requirement.
        count = len(goals) - 1
        summary = dict(doc["summary"], total=count, proved=count)
        with self.assertRaisesRegex(ValueError, "proof coverage"):
            self.check(update_release(files, obligations=goals[:-1], summary=summary))

    def test_archive_and_fixture_agreeing_on_a_bad_signature_is_insufficient(self):
        files = self.fixture()
        data = approval.fixture(True)
        bad = self.signers["provider-signatures.json"].sign(files["subject.json"] + b" ")
        data["approvals"]["crypto"]["signature"] = bad.hex()
        (self.root / "provider-signatures.json").write_bytes(encode(data))
        files["reviews/" + data["reviewer"] + ".sig"] = bad
        with self.assertRaisesRegex(ValueError, "invalid signature"):
            self.check(files)

    def test_operator_marker_requires_attested_archives_and_external_quorum(self):
        directory = self.root / "provider"
        directory.mkdir()
        files = {name: self.fixture(name) for name in ("crypto", "tls")}
        for name, entries in files.items():
            (directory / (name + ".zip")).write_bytes(pack(entries))
        traces = receipt.run_checker("windows/tls_cases", ["expected"], [])
        tls = dict(arch="aarch64", object=receipt.digest("tool", b"object"),
                   provider=receipt.digest("tool", self.provider), schema="makoto.windows.tls-traces.v1",
                   traces=traces.decode("ascii"))
        (directory / bundle.TLS_REPORT).write_bytes(encode(tls))
        inputs = credentials(entries["subject.json"] for entries in files.values())
        self.enterContext(patch.dict(os.environ, environment(*inputs)))
        self.enterContext(redirect_stdout(io.StringIO()))
        records = {name: approval.record(name, entries["subject.json"], inputs) for name, entries in files.items()}
        marker = directory / approval.MARKER
        marker.write_bytes(encode(records))
        build = receipt.producer_identity("aarch64", 123, 1, "a" * 40)
        manifest = receipt.manifest(directory, build)
        self.assertIn(approval.MARKER, json.loads(manifest)["sha256"])
        (directory / receipt.MANIFEST).write_bytes(manifest)

        def check(signed=True, operator=True):
            bundle.check_group(directory, "aarch64", "provider", signed=signed, operator=operator)

        check()
        with self.assertRaisesRegex(ValueError, "attested"):
            check(signed=False)
        with self.assertRaisesRegex(ValueError, "inventory"):
            check(operator=False)
        for bad in ({"crypto": records["crypto"]}, {**records, "tls": records["crypto"]},
                    {**records, "tls": dict(records["tls"], required=2.0)},
                    {**records, "tls": dict(records["tls"], policy_sha256="other")}):
            marker.write_bytes(encode(bad))
            with self.assertRaisesRegex(ValueError, "operator review"):
                check()
        marker.write_bytes(encode(records))
        signatures = inputs[1]
        signatures[records["tls"]["subject"][7:]].popitem()
        with patch.dict(os.environ, environment(*inputs)), self.assertRaisesRegex(ValueError, "quorum"):
            check()
        other = self.provider + b"\n"
        runtime = dict(components=[dict(id="windows-static-crypto/1", digest=receipt.digest("tool", other))])
        changed = update_release({**files["crypto"], "provider.lock": other}, runtime=runtime)
        (directory / "crypto.zip").write_bytes(pack(changed))
        with self.assertRaisesRegex(ValueError, "different provider"):
            check()
        (directory / "crypto.zip").write_bytes(pack(files["crypto"]))
        (directory / bundle.TLS_REPORT).write_bytes(encode(dict(tls, object="other")))
        with self.assertRaisesRegex(ValueError, "TLS trace"):
            check()
        marker.unlink()
        with self.assertRaisesRegex(ValueError, "inventory"):
            check()

    def test_groups_do_not_overlap_or_admit_partial_uploads(self):
        self.assertTrue(bundle.GROUPS["provider"].isdisjoint(bundle.GROUPS["reviewed"]))
        self.assertEqual(len(bundle.GROUPS["reviewed"]), 13)
        with tempfile.TemporaryDirectory() as tmp:
            for group in bundle.GROUPS:
                with self.subTest(group=group), self.assertRaisesRegex(ValueError, "wrong release inventory"):
                    bundle.check_group(Path(tmp), "x86_64", group, signed=True)
