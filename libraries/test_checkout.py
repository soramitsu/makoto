"""Offline checks for the independent Kamotsu library checkout command."""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

if __package__:
    from . import checkout
else:
    import checkout


class CheckoutTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.pin = {
            "url": "https://github.com/soramitsu/makoto-byteorder.git",
            "revision": "a" * 40,
            "sha256": "b" * 64,
        }

    def write_sources(self, name="byteorder"):
        fields = "".join(f'{key} = "{value}"\n' for key, value in self.pin.items())
        (self.root / "sources.toml").write_text(f'[libraries."{name}"]\n{fields}')

    def test_invalid_pins_fail_before_checkout(self):
        self.write_sources()
        self.assertEqual(checkout.load_sources(self.root), {"byteorder": self.pin})
        self.write_sources("../escape")
        with self.assertRaisesRegex(ValueError, "package name"):
            checkout.load_sources(self.root)
        for key, value in (("url", "file:///tmp"), ("revision", "main"), ("sha256", "123")):
            with self.subTest(key=key), patch.dict(self.pin, {key: value}):
                self.write_sources()
                with self.assertRaises(ValueError):
                    checkout.load_sources(self.root)

    def test_digest_binds_mode_path_bytes_and_rejects_symlinks(self):
        checkout.git(self.root, "init", "--object-format=sha1")
        src = self.root / "src"
        src.mkdir()
        (src / "a").write_bytes(b"one")
        (src / "b").write_bytes(b"two")
        checkout.git(self.root, "add", "src")
        expected = hashlib.sha256(
            b"100644 src/a\0" + hashlib.sha256(b"one").digest()
            + b"100644 src/b\0" + hashlib.sha256(b"two").digest()
        ).hexdigest()
        self.assertEqual(checkout.source_digest(self.root), expected)
        (src / "a").write_bytes(b"changed")
        self.assertNotEqual(checkout.source_digest(self.root), expected)
        src.rename(self.root / "actual")
        src.symlink_to(self.root / "actual", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "regular file"):
            checkout.source_digest(self.root)

    def test_check_only_reports_missing_and_preserves_existing_paths(self):
        self.write_sources()
        script = self.root / "checkout.py"
        script.write_bytes(Path(checkout.__file__).read_bytes())
        result = subprocess.run(
            [sys.executable, script, "--check"], capture_output=True, text=True,
            env={**os.environ, "GIT_ALLOW_PROTOCOL": "file"},
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("checkout missing", result.stdout)
        destination = self.root / "byteorder"
        self.assertFalse(destination.exists())
        destination.mkdir()
        with self.assertRaisesRegex(ValueError, "independent"):
            checkout.checkout(self.root, "byteorder", self.pin, False)
        self.assertTrue(destination.is_dir())
        destination.rmdir()
        destination.symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "independent"):
            checkout.checkout(self.root, "byteorder", self.pin, False)
        self.assertTrue(destination.is_symlink())

    def test_release_export_binds_input_patch_and_result_without_touching_a_checkout(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_sources(root)
        patches = checkout.release_patches(root, packages)
        if any(not (root / p / ".git").exists() for p in ("norito", "sha2", "simdutf8")):
            self.skipTest("populate Norito, SHA-2 and simdutf8 for the pinned export")
        new = self.root / "out"
        status = lambda: checkout.git(root / "sha2", "status", "--porcelain", "--untracked-files=all")
        before = status()
        for key, change in (("sha256", "0" * 64), ("bytes", b"bad patch")):
            with patch.dict(patches["sha2"], {key: change}), self.assertRaisesRegex(ValueError, "patch"):
                checkout.export_release(root, packages, patches, "sha2", new)
            self.assertFalse(new.exists())
        with patch.dict(packages["sha2"], sha256="0" * 64), self.assertRaisesRegex(ValueError, "upstream"):
            checkout.export_release(root, packages, patches, "sha2", new)
        self.assertFalse(new.exists())
        names = checkout.export_release(root, packages, patches, "norito", new)
        self.assertEqual(names, ["norito", "sha2", "simdutf8"])
        self.assertEqual((new / "sha2/src/sha2.spec.mkt").read_text().count("example compress("), 2)
        self.assertFalse(any(new.rglob(".git")))
        with self.assertRaisesRegex(ValueError, "already exists"):
            checkout.export_release(root, packages, patches, "norito", new)
        self.assertEqual(before, status())

    def test_compatibility_release_preserves_the_api_and_known_answers(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_sources(root)
        patches = checkout.release_patches(root, packages)
        services = checkout.release_patches(root, packages, services=True)
        functions = {
            "sha1": {"sha1": ("new", "update", "finalize", "digest")},
            "base64": {"base64": ("encoded_len", "encode", "decode")},
            "num_bigint": {
                "biguint": ("significant_len", "compare", "checked_add_assign", "checked_sub_assign",
                            "checked_mul_add_small", "rem_small", "div_rem_small"),
                "signed_le": ("encoded_len", "write"),
            },
        }

        def definitions(source):
            return [line.removesuffix(";") for line in source.splitlines() if line.startswith("pub fn ")]

        def cases(source):
            # The vector helper contracts may change. Every original test
            # body, including the expected bytes, must stay intact.
            return [test.split("\n}", 1)[0] for test in source.split("#[test]")[1:]]

        for name, modules in functions.items():
            with self.subTest(name=name):
                self.assertEqual(patches[name], services[name])
                if not (root / name / ".git").exists():
                    self.skipTest(f"populate {name} for the pinned compatibility export")
                original, release = self.root / (name + "-original"), self.root / (name + "-release")
                checkout.export_release(root, packages, {}, name, original)
                with patch.dict(patches[name], sha256="0" * 64), self.assertRaisesRegex(ValueError, "patch"):
                    checkout.export_release(root, packages, patches, name, release)
                self.assertFalse(release.exists())
                checkout.export_release(root, packages, patches, name, release)
                manifest = Path(name) / "Kamotsu.toml"
                self.assertEqual((original / manifest).read_bytes(), (release / manifest).read_bytes())
                for module, public in modules.items():
                    spec = Path(name) / "src" / (module + ".spec.mkt")
                    before, after = ((path / spec).read_text() for path in (original, release))
                    self.assertEqual(definitions(before), definitions(after))
                    for func in public:
                        self.assertEqual(after.count(f"example {func}("), 2)
                    body = Path(name) / "src" / (module + ".mkt")
                    answers = cases((original / body).read_text())
                    self.assertTrue(answers)
                    current = cases((release / body).read_text())
                    if module == "signed_le":
                        self.assertIn("fn sign_extension_at_the_word_limit()", current.pop())
                    self.assertEqual(current, answers)

    def test_shared_arithmetic_trial_preserves_signatures_and_original_tests(self):
        root = Path(checkout.__file__).resolve().parent
        name = "iroha_primitives"
        if not (root / name / ".git").exists():
            self.skipTest(f"populate {name} for the shared arithmetic trial")
        pins = checkout.load_sources(root)
        trial = checkout.release_patches(root / "studies/host-callers", pins)
        self.assertNotIn(name, checkout.release_patches(root, pins, services=True))
        old, new = self.root / "old", self.root / "new"
        for dest, overlay in ((old, None), (new, trial[name])):
            dest.mkdir()
            checkout.export_package(root, dest, name, pins[name], overlay)
        self.assertEqual((old / name / "Kamotsu.toml").read_bytes(),
                         (new / name / "Kamotsu.toml").read_bytes())
        # Include multi-line argument lists, array types and return types.
        signature = re.compile(r"^pub fn \w+\([^)]*\) -> [^;\n{]+", re.M)
        body = re.compile(r"^#\[test\]\nfn .*?^}", re.M | re.S)
        for module, count in (("chain_label", 2), ("numeric_frame", 2), ("quantity", 6), ("rs16", 6)):
            with self.subTest(module=module):
                for suffix in (".spec.mkt", ".mkt"):
                    path = Path(name) / "src" / (module + suffix)
                    before, after = ((d / path).read_text() for d in (old, new))
                    original = signature.findall(before)
                    self.assertEqual(len(original), before.count("pub fn "))
                    self.assertTrue(original)
                    self.assertEqual(signature.findall(after), original)
                    if suffix == ".spec.mkt":
                        # Private recursive specifications may constrain their arguments.
                        for declaration in signature.finditer(after):
                            contract = after[declaration.end():].split(";", 1)[0]
                            self.assertNotRegex(contract, r"(?m)^\s*requires\b")
                    else:
                        self.assertEqual(len(body.findall(before)), count)
                        self.assertEqual(body.findall(after), body.findall(before))

    def test_configuration_trial_keeps_all_readers_and_upstream_tests(self):
        root = Path(checkout.__file__).resolve().parent
        name = "iroha_config"
        if not (root / name / ".git").exists():
            self.skipTest(f"populate {name} for the configuration trial")
        pins = checkout.load_sources(root)
        trial = checkout.release_patches(root / "studies/host-callers", pins, services=True)
        self.assertNotIn(name, checkout.release_patches(root, pins, services=True))
        old, new = self.root / "old", self.root / "new"
        for dest, overlay in ((old, None), (new, trial[name])):
            dest.mkdir()
            checkout.export_package(root, dest, name, pins[name], overlay)
        manifest = tomllib.loads((new / name / "Kamotsu.toml").read_text())
        self.assertEqual(manifest["capabilities"], {"fs": True, "io": True})
        self.assertEqual(manifest["toolchain"]["proof_profile"], "makoto-linear/4")
        signature = re.compile(r"^pub fn (\w+)(\([^)]*\) -> .+?);?$", re.M)
        body = re.compile(r"^#\[test\]\nfn .*?^}", re.M | re.S)
        for module, tests in [("handshake_config", 4), ("nexus_baseline", 2), ("operator_profile", 6)]:
            with self.subTest(module=module):
                src = Path(name) / "src"
                before, after = [(d / src / f"{module}.mkt").read_text() for d in (old, new)]
                self.assertEqual(len(body.findall(before)), tests)
                self.assertEqual(body.findall(after), body.findall(before))
                before, after = [(d / src / f"{module}.spec.mkt").read_text() for d in (old, new)]
                self.assertEqual(signature.findall(after), signature.findall(before))
                self.assertNotRegex(after, r"(?m)^\s*requires\b")
                self.assertCountEqual(re.findall(r"^example (\w+)\(", after, re.M),
                                      [item for item, _ in signature.findall(before)] * 2)

    def test_field_trials_keep_the_public_api_and_all_upstream_vectors(self):
        root = Path(checkout.__file__).resolve().parent
        pins = checkout.load_sources(root)
        trial = checkout.release_patches(root / "studies/host-callers", pins)
        catalog = checkout.release_patches(root, pins, services=True)
        # Keep the entire fixed-width return type, including its internal semicolon.
        signature = re.compile(r"^pub fn \w+\([^)]*\) -> (?:\[[^\]]+\]|\w+)(?=;| \{|$)", re.M)
        layout = re.compile(r"^pub struct \w+ \{.*?^}", re.M | re.S)
        body = re.compile(r"^#\[test\]\nfn .*?^}", re.M | re.S)
        for name, module, functions, tests in (
            ("blst", "bls_min_pk", 8, 7), ("blake2", "blake2", 13, 10),
            ("curve25519_dalek", "edwards", 6, 7),
        ):
            with self.subTest(name=name):
                self.assertNotIn(name, catalog)
                self.assertIn(name, trial)
                if not (root / name / ".git").exists():
                    self.skipTest(f"populate {name} for the field trial")
                old, new = self.root / "old", self.root / "new"
                for dest, overlay in ((old, None), (new, trial[name])):
                    dest.mkdir(exist_ok=True)
                    checkout.export_package(root, dest, name, pins[name], overlay)
                manifest = Path(name) / "Kamotsu.toml"
                self.assertEqual((old / manifest).read_bytes(), (new / manifest).read_bytes())
                for suffix in (".spec.mkt", ".mkt"):
                    path = Path(name) / "src" / (module + suffix)
                    before, after = ((d / path).read_text() for d in (old, new))
                    self.assertEqual(len(signature.findall(before)), functions)
                    self.assertEqual(after.count("pub fn "), functions)
                    self.assertEqual(signature.findall(after), signature.findall(before))
                    self.assertEqual(layout.findall(after), layout.findall(before))
                    if suffix == ".spec.mkt":
                        self.assertNotRegex(after, r"(?m)^\s*requires\b")
                        continue
                    if name == "blake2":
                        # Only these three new lines may differ inside the tests.
                        for fact in ("state.bytes as int <= n as int",
                                     "initial.inner.bytes as int <= i as int",
                                     "expected.bytes as int <= i as int"):
                            line = f"        invariant {fact}\n"
                            self.assertEqual(after.count(line), 1)
                            after = after.replace(line, "")
                    self.assertEqual(len(body.findall(before)), tests)
                    self.assertEqual(body.findall(after), body.findall(before))

    def test_services_export_keeps_legacy_consumers_on_the_original_library(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_sources(root)
        ordinary = checkout.release_patches(root, packages)
        services = checkout.release_patches(root, packages, services=True)
        self.assertNotIn("zeroize", ordinary)
        self.assertIn("zeroize", services)
        self.assertEqual(services["sha2"], ordinary["sha2"])
        if not (root / "zeroize/.git").exists():
            self.skipTest("populate zeroize for the pinned services export")
        new = self.root / "services"
        with self.assertRaisesRegex(ValueError, "no Makoto 0.2 export"):
            checkout.export_release(root, packages, ordinary, "zeroize", new, services=True)
        self.assertFalse(new.exists())
        with patch.dict(services["zeroize"], sha256="0" * 64), self.assertRaisesRegex(ValueError, "patch"):
            checkout.export_release(root, packages, services, "zeroize", new, services=True)
        self.assertFalse(new.exists())
        checkout.export_release(root, packages, services, "zeroize", new, services=True)
        old = self.root / "ordinary"
        checkout.export_release(root, packages, ordinary, "zeroize", old)
        spec = "zeroize/src/zeroize.spec.mkt"
        self.assertIn("uses io", (old / spec).read_text())
        self.assertNotIn("uses io", (new / spec).read_text())
        self.assertEqual((new / spec).read_text().count("example bytes("), 3)
        self.assertEqual((new / "zeroize/src/zeroize.mkt").read_bytes(), (old / "zeroize/src/zeroize.mkt").read_bytes())

    def test_websocket_service_exports_the_mixed_profile_closure(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_sources(root)
        names = ["base64", "getrandom", "sha1", "simdutf8", "tungstenite"]
        if any(not (root / name / ".git").exists() for name in names):
            self.skipTest("populate the WebSocket closure to check the services export")
        patches = checkout.release_patches(root, packages, services=True)
        dest = self.root / "ws"
        with patch.dict(patches["sha1"], sha256="0" * 64), self.assertRaisesRegex(ValueError, "patch"):
            checkout.export_release(root, packages, patches, "tungstenite", dest, services=True)
        self.assertFalse(dest.exists())
        exported = checkout.export_release(root, packages, patches, "tungstenite", dest, services=True)
        self.assertEqual(exported, names)
        for name in names:
            manifest = tomllib.loads((dest / name / "Kamotsu.toml").read_text())
            version = "0.2.0" if name in ("tungstenite", "getrandom") else "0.1.0"
            self.assertEqual(manifest["toolchain"]["makoto"], version)
        ws = dest / "tungstenite"
        manifest = tomllib.loads((ws / "Kamotsu.toml").read_text())
        self.assertEqual(manifest["capabilities"], {"net": True, "rand": True, "time": True})
        grants = tomllib.loads((ws / "Kotowari.toml").read_text())["capabilities"]["allow"]
        self.assertCountEqual(grants, manifest["capabilities"])
        calls = (ws / "src/websocket.mkt").read_text()
        self.assertIn("os_send(", calls)
        self.assertIn("os_recv(", calls)
        self.assertNotIn("os_write(", calls)
        self.assertNotIn("os_read(", calls)

    def test_services_host_exports_keep_effects_and_word_api_opt_in(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_sources(root)
        ordinary = checkout.release_patches(root, packages)
        services = checkout.release_patches(root, packages, services=True)
        for name, module, effect, policy in [
            ("getrandom", "getrandom", "rand", "conformance/Kotowari.toml"),
            ("tempfile", "named_temp", "fs", "Kotowari.toml"),
            ("iroha_observer_store", "observer_store", "fs", "Kotowari.toml"),
        ]:
            with self.subTest(package=name):
                self.assertNotIn(name, ordinary)
                self.assertIn(name, services)
                if not (root / name / ".git").exists():
                    self.skipTest(f"populate {name} for the pinned services export")
                new, old = self.root / (name + "-new"), self.root / (name + "-old")
                with patch.dict(services[name], sha256="0" * 64), self.assertRaisesRegex(ValueError, "patch"):
                    checkout.export_release(root, packages, services, name, new, services=True)
                self.assertFalse(new.exists())
                checkout.export_release(root, packages, services, name, new, services=True)
                checkout.export_release(root, packages, ordinary, name, old)
                spec = f"src/{module}.spec.mkt"
                before, after = (path / name / spec for path in (old, new))
                self.assertIn("uses io", before.read_text())
                self.assertIn("uses " + effect, after.read_text())
                self.assertNotIn("uses io", after.read_text())
                manifest = tomllib.loads((new / name / "Kamotsu.toml").read_text())
                ceiling = tomllib.loads((new / name / policy).read_text())
                self.assertEqual(manifest["capabilities"], {effect: True})
                self.assertEqual(ceiling["capabilities"]["allow"], [effect])
                if name == "getrandom":
                    for word in ("u32", "u64"):
                        self.assertIn(f"random_{word}() -> Option<{word}>", before.read_text())
                        self.assertIn(f"random_{word}() -> Result<{word}, i64>", after.read_text())

    def test_configuration_exports_keep_services_opt_in(self):
        root = Path(__file__).resolve().parent
        packages = checkout.load_sources(root)
        names = ["iroha_config_base", "norito", "sha2", "simdutf8", "toml"]
        if not all((root / name / ".git").exists() for name in names):
            self.skipTest("populate the five configuration dependency repositories")
        ordinary = checkout.release_patches(root, packages)
        services = checkout.release_patches(root, packages, services=True)
        old, new = self.root / "classic", self.root / "services"
        for name in ("iroha_config_base", "toml"):
            with self.subTest(name=name), patch.dict(services[name], sha256="0" * 64):
                with self.assertRaisesRegex(ValueError, "patch"):
                    checkout.export_release(root, packages, services, names[0], new, services=True)
                self.assertFalse(new.exists())
        self.assertEqual(checkout.export_release(root, packages, ordinary, names[0], old), names)
        exported = checkout.export_release(root, packages, services, names[0], new, services=True)
        self.assertEqual(exported, names)

        def manifest(directory):
            return tomllib.loads((directory / "Kamotsu.toml").read_text())

        for name in names:
            self.assertEqual(manifest(old / name)["toolchain"]["makoto"], "0.1.0")
            if name in ("iroha_config_base", "toml"):
                for package in (new / name, new / name / "conformance"):
                    tools = manifest(package)["toolchain"]
                    self.assertEqual(tools["makoto"], "0.2.0")
                    self.assertEqual(tools["proof_profile"], "makoto-linear/4")
            else:
                self.assertEqual(manifest(new / name), manifest(old / name))
        self.assertFalse(manifest(new / "toml").get("capabilities"))
        self.assertEqual(manifest(new / names[0])["capabilities"], {"fs": True})
        policy = tomllib.loads((new / names[0] / "Kotowari.toml").read_text())
        self.assertEqual(policy["capabilities"]["allow"], ["fs"])
        self.assertEqual(manifest(new / names[0] / "conformance")["capabilities"],
                         {"fs": True, "io": True, "env": True})

    def test_changed_patch_is_refused_before_export(self):
        self.write_sources()
        (self.root / "patches").mkdir()
        (self.root / "patches/test.patch").write_bytes(b"changed")
        with (self.root / "sources.toml").open("a") as f:
            f.write(f'[release.byteorder]\npatch = "test.patch"\npatch_sha256 = "{"a"*64}"\nsha256 = "{"b"*64}"\n')
        with self.assertRaisesRegex(ValueError, "patch SHA-256"):
            checkout.release_patches(self.root, checkout.load_sources(self.root))

    def test_pinned_local_fetch_and_refusals(self):
        # Reuse an existing signed history, so this test needs no signing key.
        fixture = Path(__file__).resolve().parent / "byteorder"
        if not (fixture / ".git").exists():
            self.skipTest("populate byteorder to exercise the local Git transport")
        self.pin["revision"] = checkout.git(fixture, "rev-parse", "HEAD").decode().strip()
        self.pin["sha256"] = checkout.source_digest(fixture)
        destination = self.root / "byteorder"
        offline = {
            "GIT_ALLOW_PROTOCOL": "file",
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": f"url.{fixture.as_uri()}.insteadOf",
            "GIT_CONFIG_VALUE_0": self.pin["url"],
        }
        with patch.dict(os.environ, offline):
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                checkout.checkout(self.root, "byteorder", {**self.pin, "sha256": "0" * 64}, False)
            self.assertEqual(list(self.root.iterdir()), [])
            checkout.checkout(self.root, "byteorder", self.pin, False)
            checkout.checkout(self.root, "byteorder", self.pin, True)
            with self.assertRaisesRegex(ValueError, "package name mismatch"):
                checkout.verify(destination, "wrong", self.pin)
            for key, value in (("revision", "0" * 40), ("url", "https://github.com/other/lib")):
                with self.subTest(key=key), self.assertRaises(ValueError):
                    checkout.checkout(self.root, "byteorder", {**self.pin, key: value}, False)
            manifest = destination / "Kamotsu.toml"
            manifest.write_text("local edits")
            with self.assertRaisesRegex(ValueError, "local changes"):
                checkout.checkout(self.root, "byteorder", self.pin, False)
            self.assertEqual(manifest.read_text(), "local edits")


if __name__ == "__main__":
    unittest.main()
