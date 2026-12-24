"""Offline checks for the independent Kamotsu library checkout command."""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import call, patch

if __package__:
    from . import checkout
    from .studies.blake2_tests import original_tests as original_blake2_tests
else:
    import checkout
    from studies.blake2_tests import original_tests as original_blake2_tests


def verified_ports(root, packages):
    """Account for development patches without selecting them for export."""
    manifest = checkout.regular_file(root, "patches/ports.toml")
    ports = tomllib.loads(manifest.read_text(encoding="utf-8"))
    files = set()
    for name, spec in ports.items():
        if (name not in packages or not isinstance(spec, dict)
                or set(spec) != {"revision", "patch_sha256"}
                or spec["revision"] != packages[name]["revision"]):
            raise ValueError(f"invalid port pin for {name}")
        filename = f"{name}-{spec['revision'][:8]}-port.patch"
        path = checkout.regular_file(root, "patches/" + filename)
        if hashlib.sha256(path.read_bytes()).hexdigest() != spec["patch_sha256"]:
            raise ValueError(f"{name} port patch SHA-256 mismatch")
        files.add(filename)
    return files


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

    def test_checkout_preserves_lf_with_automatic_crlf_enabled(self):
        upstream = self.root / "upstream"
        upstream.mkdir()
        checkout.git(upstream, "init", "--object-format=sha1")
        checkout.git(upstream, "config", "core.autocrlf", "false")
        content = b'[package]\nname = "byteorder"\n'
        (upstream / "Kamotsu.toml").write_bytes(content)
        checkout.git(upstream, "add", "Kamotsu.toml")
        checkout.git(upstream, "-c", "user.name=Test", "-c", "user.email=test@example.org",
                     "-c", "commit.gpgsign=false", "commit", "-m", "library")
        pin = dict(url=upstream.as_uri(), sha256=checkout.source_digest(upstream),
                   revision=checkout.git(upstream, "rev-parse", "HEAD").decode().strip())
        config = self.root / "gitconfig"
        config.write_text("[core]\n    autocrlf = true\n", encoding="ascii")
        with patch.dict(os.environ, GIT_CONFIG_GLOBAL=str(config), GIT_ALLOW_PROTOCOL="file"):
            checkout.checkout(self.root, "byteorder", pin, False)
            checkout.checkout(self.root, "byteorder", pin, True)
            self.assertEqual((self.root / "byteorder/Kamotsu.toml").read_bytes(), content)
            self.assertEqual(checkout.git(upstream, "config", "--global", "core.autocrlf").strip(), b"true")

    def test_fetch_retries_ssl_timeout_at_original_pin(self):
        timeout = ValueError("git fetch failed fatal: unable to access 'origin': SSL connection timeout")
        revision = self.pin["revision"]
        with patch.object(checkout, "git", side_effect=[timeout, b""]) as git, \
                patch.object(checkout.time, "sleep") as sleep:
            checkout.fetch_revision(self.root, revision)
        self.assertEqual(git.call_args_list,
                         [call(self.root, "fetch", "--depth=1", "--no-tags", "origin", revision)] * 2)
        sleep.assert_called_once_with(2)

    def test_fetch_stops_at_retry_limit_and_preserves_last_failure(self):
        failures = [ValueError(f"git fetch failed: connection timed out {i}") for i in range(3)]
        with patch.object(checkout, "git", side_effect=failures) as git, \
                patch.object(checkout.time, "sleep") as sleep:
            with self.assertRaises(ValueError) as raised:
                checkout.fetch_revision(self.root, self.pin["revision"])
        self.assertIs(raised.exception, failures[-1])
        self.assertEqual(git.call_count, 3)
        self.assertEqual(sleep.call_args_list, [call(2), call(6)])

    def test_permanent_fetch_failures_are_not_retried(self):
        for reason in ("SSL certificate problem", "Authentication failed", "not our ref",
                       "The requested URL returned error: 404"):
            with self.subTest(reason=reason), patch.object(checkout, "git", side_effect=ValueError(reason)) as git, \
                    patch.object(checkout.time, "sleep") as sleep:
                with self.assertRaisesRegex(ValueError, reason):
                    checkout.fetch_revision(self.root, self.pin["revision"])
                git.assert_called_once()
                sleep.assert_not_called()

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

    def test_linked_digest_includes_auxiliary_files_package_names_and_modes(self):
        folder = self.root / "client"
        folder.mkdir()
        (folder / "src").mkdir()
        (folder / "src/main.mkt").write_bytes(b"fn main() {}")
        auxiliary = folder / "README.md"
        auxiliary.write_bytes(b"usage")
        auxiliary.chmod(0o755)
        initial = checkout.exported_digests(self.root, ["client"])
        checksum = checkout.closure_digest(initial)
        self.assertNotEqual(checksum, checkout.closure_digest({"peer": initial["client"]}))
        checkout.git(folder, "init", "--object-format=sha1")
        checkout.git(folder, "add", "--force", ".")
        self.assertEqual(checkout.source_digest(folder), initial["client"])
        with self.assertRaisesRegex(ValueError, "unexpected packages"):
            checkout.exported_digests(self.root, ["client", "absent"])
        with self.assertRaisesRegex(ValueError, "unexpected entry"):
            checkout.exported_digests(self.root, ["client"])
        shutil.rmtree(folder / ".git")
        auxiliary.chmod(0o644)
        self.assertNotEqual(initial, checkout.exported_digests(self.root, ["client"]))
        auxiliary.chmod(0o755)
        auxiliary.write_bytes(b"changed")
        self.assertNotEqual(initial, checkout.exported_digests(self.root, ["client"]))
        auxiliary.unlink()
        auxiliary.symlink_to("src/main.mkt")
        with self.assertRaisesRegex(ValueError, "unexpected entry"):
            checkout.exported_digests(self.root, ["client"])

    def test_linked_services_are_root_scoped_and_fail_before_publication(self):
        root = Path(__file__).resolve().parent
        packages = checkout.load_export_sources(root)
        patches = checkout.release_patches(root, packages, services=True)
        linked = tomllib.loads((root / "sources.toml").read_text())["linked_services"]
        host = root / "studies/host-callers"
        self.assertEqual(linked.keys(), tomllib.loads((host / "sources.toml").read_text())["services"].keys())
        combined = checkout.host_patches(root, packages, patches)
        self.assertFalse(linked.keys() & patches.keys())
        self.assertNotIn("norito", patches)
        self.assertIn("norito", combined)
        with self.assertRaisesRegex(ValueError, "replace"):
            checkout.host_patches(root, packages, combined)
        if any(not (root / name / ".git").exists() for name in [*combined, "simdutf8", "aead"]):
            self.skipTest("populate the host caller closures to check their linked exports")

        shared = {}
        for name, count in (("iroha_config", 12), ("iroha", 38), ("iroha_p2p", 46)):
            with self.subTest(name=name):
                destination = self.root / name
                exported = checkout.export_catalog(root, packages, patches, name, destination, services=True)
                self.assertEqual(len(exported), count)
                self.assertEqual(checkout.closure_digest(exported), linked[name])
                self.assertFalse(any(destination.rglob(".git")))
                for item, digest in exported.items():
                    self.assertEqual(shared.setdefault(item, digest), digest, item)
                toolchain = tomllib.loads((destination / name / "Kamotsu.toml").read_text())["toolchain"]
                self.assertEqual(toolchain["makoto"], "0.2.0")
                self.assertEqual(toolchain["proof_profile"], "makoto-linear/4")
                sources = [path.read_text() for path in destination.glob("*/src/*.mkt")]
                self.assertTrue(any("#[contract_model(" in text for text in sources))
                self.assertFalse(any("#[contract_cases(" in text for text in sources))
                capabilities = tomllib.loads((destination / name / "Kamotsu.toml").read_text())["capabilities"]
                self.assertTrue(capabilities["alloc"])
                self.assertNotIn("io", capabilities)
                with self.assertRaisesRegex(ValueError, "already exists"):
                    checkout.export_catalog(root, packages, patches, name, destination, services=True)
        self.assertEqual(len(shared), 54)
        rejected = self.root / "rejected"
        with patch.object(checkout, "closure_digest", return_value="0" * 64):
            with self.assertRaisesRegex(ValueError, "linked services SHA-256 mismatch"):
                checkout.export_catalog(root, packages, patches, "iroha_config", rejected, services=True)
        self.assertFalse(rejected.exists())

    def test_release_export_binds_input_patch_and_result_without_touching_a_checkout(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_export_sources(root)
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

    def test_every_patch_belongs_to_a_manifest_and_matches_its_pin(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_sources(root)
        for directory in (root, root / "studies/host-callers", root / "studies/native-check"):
            with self.subTest(directory=directory):
                # A services patch can replace a release patch for the same library.
                # Read both selections so the original patch is also checked.
                expected = set()
                for services in (False, True):
                    patches = checkout.release_patches(directory, packages, services=services)
                    expected.update(spec["patch"] for spec in patches.values())
                if directory == root:
                    ports = verified_ports(root, packages)
                    self.assertTrue(ports.isdisjoint(expected))
                    expected.update(ports)
                actual = {p.name for p in (directory / "patches").glob("*.patch")}
                self.assertEqual(actual, expected)

    def test_port_patch_binds_full_library_revision_and_patch_bytes(self):
        directory = self.root / "patches"
        directory.mkdir()
        packages = {"byteorder": self.pin}
        port = directory / "byteorder-aaaaaaaa-port.patch"
        port.write_bytes(b"original")
        digest = hashlib.sha256(port.read_bytes()).hexdigest()
        (directory / "ports.toml").write_text(
            f'[byteorder]\nrevision = "{self.pin["revision"]}"\npatch_sha256 = "{digest}"\n')
        self.assertEqual(verified_ports(self.root, packages), {port.name})
        with patch.dict(self.pin, revision="a" * 39 + "b"):
            with self.assertRaisesRegex(ValueError, "invalid port pin"):
                verified_ports(self.root, packages)
        port.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "patch SHA-256 mismatch"):
            verified_ports(self.root, packages)

    def test_native_check_trials_reconstruct_their_pinned_trees(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_export_sources(root)
        trials = checkout.release_patches(root / "studies/native-check", packages)
        self.assertEqual(set(trials), {
            "base64", "ctr", "ed25519", "ghash", "hex", "hkdf", "hmac", "memchr",
            "polyval", "sha1", "sha2", "sm4", "subtle", "zeroize",
        })
        if any(not (root / name / ".git").exists() for name in trials):
            self.skipTest("populate the native-check study libraries for the pinned exports")
        for name in trials:
            with self.subTest(package=name):
                destination = self.root / name
                exported = checkout.export_release(root, packages, trials, name, destination)
                self.assertIn(name, exported)
                self.assertTrue(set(exported) <= trials.keys())
                if name == "hkdf":
                    self.assertEqual(exported, ["hkdf", "hmac", "sha2"])

    def test_compatibility_release_preserves_the_api_and_known_answers(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_export_sources(root)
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

    def check_example_pairs(self, spec, count):
        names = re.findall(r"^pub fn (\w+)\(", spec, re.M)
        self.assertEqual(len(names), count)
        # Unit calls can omit the result. Host operations use admits and forbids.
        examples = re.findall(r"^example (\w+)\((?:(?!^example ).)*?\)\s*(==|!=|;|admits\b|forbids\b)",
                              spec, re.M | re.S)
        self.assertEqual(len(examples), len(re.findall(r"^example ", spec, re.M)))
        pairs = [(fn, op in ("==", ";", "admits")) for fn, op in examples]
        self.assertCountEqual(pairs, [(fn, positive) for fn in names for positive in (True, False)])

    def test_example_pairs_require_opposite_results_for_each_function(self):
        spec = """pub fn read() -> bool uses io;
pub fn clear(out: &mut [u8]);
example read() admits true;
example read() forbids false;
example clear([1] => [0]);
example clear([1] => [1]) != ();
"""
        self.check_example_pairs(spec, 2)
        for edited in (spec.replace("forbids", "admits"), spec.replace(" != ()", "")):
            with self.assertRaises(AssertionError):
                self.check_example_pairs(edited, 2)

    def test_host_trial_only_publishes_two_frame_specifications_in_norito(self):
        root = Path(checkout.__file__).resolve().parent
        if not (root / "norito/.git").exists():
            self.skipTest("populate norito for the frame specification trial")
        pins = checkout.load_export_sources(root)
        trial = checkout.release_patches(root / "studies/host-callers", pins)
        self.assertNotIn("norito", checkout.release_patches(root, pins, services=True))

        def export(folder, patch):
            dest = self.root / folder
            dest.mkdir()
            checkout.export_package(root, dest, "norito", pins["norito"], patch)
            return {p.relative_to(dest).as_posix(): p.read_bytes() for p in dest.rglob("*") if p.is_file()}

        expected = export("catalog", None)
        path = "norito/src/frame.spec.mkt"
        for function in (b"declared", b"valid"):
            declaration = b"\nspec fn " + function + b"("
            self.assertEqual(expected[path].count(declaration), 1)
            expected[path] = expected[path].replace(declaration, b"\npub " + declaration[1:])
        self.assertEqual(export("trial", trial["norito"]), expected)

    def test_shared_arithmetic_trial_preserves_signatures_and_original_tests(self):
        root = Path(checkout.__file__).resolve().parent
        name = "iroha_primitives"
        if not (root / name / ".git").exists():
            self.skipTest(f"populate {name} for the shared arithmetic trial")
        pins = checkout.load_export_sources(root)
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
                        self.check_example_pairs(after, len(original))
                        # Private recursive specifications may constrain their arguments.
                        for declaration in signature.finditer(after):
                            contract = after[declaration.end():].split(";", 1)[0]
                            self.assertNotRegex(contract, r"(?m)^\s*requires\b")
                    else:
                        if module == "numeric_frame":
                            # Restore only the three original assertions with proof-only hints.
                            after, hints = re.subn(r" by \{\n(?:        assert [^;\n]+;\n)+    \}(?=;)", "", after)
                            self.assertEqual(hints, 3)
                        if module == "quantity":
                            # Strip only the two proofs before the original decimal assertions.
                            # Each proof statement fits on a line, including any braces in its value.
                            proof = (r"^    proof \{\n(?:        (?:let expected = |assert |decimal_determined\()"
                                     r"(?:[^{}\n]|\{[^{}\n]*\})+;\n)+    \}\n")
                            for assertion in ("assert q.magnitude[0] == 1 && q.scale == 28;", "assert len == Some(30);"):
                                anchor = r"(?=    " + re.escape(assertion) + ")"
                                after, hints = re.subn(proof + anchor, "", after, flags=re.M)
                                self.assertEqual(hints, 1)
                        self.assertEqual(len(body.findall(before)), count)
                        self.assertEqual(body.findall(after), body.findall(before))

    def test_configuration_trial_keeps_all_readers_and_upstream_tests(self):
        root = Path(checkout.__file__).resolve().parent
        name = "iroha_config"
        if not (root / name / ".git").exists():
            self.skipTest(f"populate {name} for the configuration trial")
        pins = checkout.load_export_sources(root)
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
                self.check_example_pairs(after, len(signature.findall(before)))

    def test_field_trials_keep_the_public_api_and_all_upstream_vectors(self):
        self.check_library_exports({
            "blst": {"bls_min_pk": (8, 7)},
            "blake2": {"blake2": (13, 10)},
            "blake3": {"blake3": (6, 2)},
            "curve25519_dalek": {"edwards": (6, 7)},
        })

    def test_reader_and_arithmetic_trials_preserve_the_api_and_upstream_tests(self):
        self.check_library_exports({
            "bech32": {"bech32_checksum": (3, 3)},
            "httparse": {"httparse": (3, 3)},
            "k256": {"secp256k1": (2, 2)},
            "sm2": {"sm2_verify": (3, 2)},
        })

    def test_record_trials_preserve_the_api_examples_and_upstream_tests(self):
        self.check_library_exports({
            "iroha_version": {"version_wire": (5, 2), "version_diagnostic": (4, 1)},
            "iroha_data_model": {
                "i105_account": (1, 1), "compact_record": (8, 1), "keyed_schema": (1, 1), "keyed_lookup": (4, 3),
                "epoch_boundary": (2, 0), "genesis_consensus": (8, 5), "transfer_input": (12, 8),
            },
            "iroha_sumeragi": {
                "sumeragi": (12, 7), "da_manifest": (4, 1),
                "qc_wire": (11, 2),
            },
        })

    def test_byte_libraries_keep_original_api_and_tests(self):
        self.check_library_exports({
            "arrayvec": {"arrayvec": (6, 2)},
            "ed25519": {"ed25519": (4, 2)},
            "subtle": {"subtle": (6, 2)},
            "ctr": {"ctr32_be": (1, 0)},
            "itoa": {"itoa": (4, 2)},
            "hex": {"hex": (2, 3)},
            "http": {"http_status": (3, 1), "http_field": (3, 1)},
            "chacha20": {"chacha20": (3, 2)},
            "sm4": {"sm4_block": (3, 0)},
            "sm3": {"sm3": (5, 1)},
            "keccak": {"keccak": (2, 1)},
        }, catalogued=True)

    def test_field_hashes_and_account_readers_keep_original_api_and_tests(self):
        self.check_library_exports({
            "polyval": {"polyval": (6, 0)},
            "ghash": {"ghash": (5, 0)},
            "iroha_data_model": {"account_id": (4, 2)},
        })

    def test_client_keeps_original_queries_and_stream_tests(self):
        self.check_library_exports({
            "iroha": {
                "asset_query": (2, 1), "authority_query": (2, 1),
                "definition_query": (2, 2), "parameters_query": (2, 0),
                "query_envelope": (3, 0), "state_rows_query": (4, 2),
                "torii_http": (15, 6),
            },
        }, services=True)

    def test_reader_boundaries_preserve_public_signatures_and_original_tests(self):
        self.check_library_exports({
            "iroha_data_model": {
                "asset_amount_isi": (4, 1),
                "asset_literal": (1, 2),
                "block_entries": (3, 2),
                "block_header": (1, 1),
                "block_wire": (4, 3),
                "certified_outputs": (3, 5),
                "fee_receipt": (4, 1),
                "proof_attachment": (2, 2),
                "proof_input": (2, 1),
                "signed_payload": (3, 2),
                "stream_block": (1, 1),
                "transaction": (9, 7),
                "transfer_rejection": (1, 3),
            },
            "iroha_model_base": {"chain_id": (2, 3), "peer_id": (4, 4)},
            "iroha_genesis": {"genesis_epoch": (4, 1), "genesis_fees": (3, 2), "genesis_roster": (2, 1)},
            "ed25519_dalek": {"ed25519_dalek": (6, 5)},
            "iroha_torii_shared": {"canonical_get": (6, 4), "resource_names": (5, 2)},
        })

    def test_digest_and_peer_primitives_keep_original_vectors_and_api(self):
        self.check_library_exports({
            "sha3": {"sha3": (7, 4)},
            "iroha_crypto": {
                "iroha_hash": (3, 3),
                "iroha_merkle": (3, 1), "bls_pop": (1, 1), "iroha_secp256k1": (1, 1),
                "sm4_ccm": (4, 3), "sm4_gcm": (5, 3),
            },
            "argon2": {"argon2id": (1, 2)},
            "poly1305": {"poly1305": (3, 1)},
            "chacha20poly1305": {"chacha20poly1305": (6, 1)},
            "x25519_dalek": {"x25519_dalek": (2, 1)},
            "module_lattice": {"polynomial_encoding": (3, 2)},
            "ml_kem": {"mlkem768": (3, 2)},
            "ml_dsa": {"mldsa65": (2, 3)},
            "soranet_pq": {"soranet_kem": (5, 1)},
        })

    def test_peer_trial_keeps_upstream_tests_and_the_deadline_api(self):
        self.check_library_exports({
            "iroha_p2p": {
                "credit_record": (4, 1), "receive_credit": (2, 4), "delegation": (2, 0),
                "credit_session": (5, 1),
                "soranet_session": (2, 3),
                "profile_identity": (3, 1), "profile_bootstrap": (1, 0),
            },
        }, services=True)

    def original_peer_tests(self, tests):
        """Remove only the added proof steps and restore the one-line BLS loop."""
        proof = re.compile(r"^ +proof \{[^{}]*\}\n", re.M)
        self.assertEqual([len(proof.findall(body)) for body in tests], [6, 2, 2, 7])
        cases = [proof.sub("", body) for body in tests]
        for index, invariants in (
            (0, ("9 <= i && i % 2 == 1", "data[0] == 106 && data[1] == 49",
                 "forall |j in 2..9| data[j] == 0", "marked(data, (i as int - 9) / 2)",
                 "contents(data, 0, [0u8; 48])")),
            (2, ("record(out, 0, key)",)),
            (3, ("9 <= pos && pos % 2 == 1", "wire[0] == 76 && wire[1] == 34",
                 "forall |j in 2..9| wire[j] == 0", "marked(wire, (pos as int - 9) / 2)")),
        ):
            added = "".join(f"        invariant {fact}\n" for fact in invariants)
            self.assertEqual(cases[index].count(added), 1)
            cases[index] = cases[index].replace(added, "")
        cases[0] = cases[0].replace(
            "    while i < data.len()\n        decreases data.len() - i\n"
            "    {\n        data[i] = 1;\n        i += 2;\n    }",
            "    while i < data.len() decreases data.len() - i { data[i] = 1; i += 2; }")
        return cases

    def check_library_exports(self, inventory, *, services=False, catalogued=False):
        """Compare complete declarations, including array return types and multiline parameters."""
        root = Path(checkout.__file__).resolve().parent
        pins = checkout.load_export_sources(root)
        trial = checkout.release_patches(root / "studies/host-callers", pins, services=services)
        catalog = checkout.release_patches(root, pins, services=True)
        signature = re.compile(r"^pub fn (\w+)\(([^)]*)\)(?: -> ((?:\w+::)*[\w<>]*(?:\[[^\]]+\]>?)?))?(?=;| \{|$)", re.M)
        layout = re.compile(r"^pub (?:struct|enum) \w+ \{[^}]*}", re.M | re.S)
        test = re.compile(r"^#\[test\]\nfn .*?^}", re.M | re.S)
        for name, modules in inventory.items():
            with self.subTest(name=name):
                if catalogued:
                    self.assertNotIn(name, trial)
                    overlay = checkout.release_patches(root, pins)[name]
                    self.assertEqual(catalog[name], overlay)
                else:
                    self.assertNotIn(name, catalog)
                    overlay = trial[name]
                if not (root / name / ".git").exists():
                    self.skipTest(f"populate {name} for the host trials")
                old, new = self.root / "old", self.root / "new"
                for dest, patch_data in ((old, None), (new, overlay)):
                    dest.mkdir(exist_ok=True)
                    checkout.export_package(root, dest, name, pins[name], patch_data)
                manifest = Path(name) / "Kamotsu.toml"
                if services:
                    self.assertIn('makoto = "0.2.0"', (new / manifest).read_text())
                else:
                    self.assertEqual((old / manifest).read_bytes(), (new / manifest).read_bytes())
                for module, (functions, tests) in modules.items():
                    for suffix in (".spec.mkt", ".mkt"):
                        path = Path(name) / "src" / (module + suffix)
                        before, after = ((d / path).read_text() for d in (old, new))
                        original = signature.findall(before)
                        self.assertEqual(len(original), functions)
                        self.assertEqual(after.count("pub fn "), functions)
                        if services:
                            # The 0.2 peer port added one absolute deadline at four entry points.
                            deadlines = {"credit_session": {"open", "send", "receive"},
                                         "soranet_session": {"connect"}}.get(module, set())
                            self.assertLessEqual(deadlines, {fn for fn, _, _ in original})
                            for index, (fn, args, result) in enumerate(original):
                                if fn in deadlines:
                                    prefix = "\n    deadline: u64," if args.startswith("\n") else "deadline: u64, "
                                    original[index] = fn, prefix + args, result
                        self.assertEqual(signature.findall(after), original)
                        self.assertEqual(layout.findall(after), layout.findall(before))
                        if suffix == ".mkt":
                            if name == "blake2":
                                after = original_blake2_tests(after)
                            if name == "blake3":
                                # Only the three facts about the public streaming state may
                                # be added at the existing 3,073-byte vector loop.
                                loop = "    while i < 3073\n"
                                facts = (
                                    "        invariant state.chunk as int * 1024 + state.blocks as int * 64"
                                    " + state.used as int == i as int\n"
                                    "        invariant state.used <= 64 && state.blocks <= 15 && state.depth <= 54\n"
                                    "        invariant state.depth == ones(state.chunk as int)\n"
                                )
                                self.assertEqual(after.count(loop + facts), 1)
                                after = after.replace(loop + facts, loop)
                            self.assertEqual(len(test.findall(before)), tests)
                            revised = test.findall(after)
                            if module == "peer_id":
                                revised = self.original_peer_tests(revised)
                            if module == "sumeragi":
                                # Only the bitmap loop facts and the two proof blocks
                                # immediately before the original checks may differ.
                                facts = ("        invariant forall |j in 0..i| boundary[j] == 255\n"
                                         "        invariant forall |j in i..128| boundary[j] == 0\n")
                                self.assertEqual(revised[2].count(facts), 1)
                                revised[2] = revised[2].replace(facts, "")
                                for index, next_line in (
                                    (2, "    let last = exact_signers(1024, &boundary);"),
                                    (3, "    assert accepted && !wrong_size && !height && !epoch && !digest && !instance;"),
                                ):
                                    block = re.compile(r"^    proof \{\n(?:        (?:assert |counted\()[^;{}\n]+;\n)+"
                                                       r"    \}\n(?=" + re.escape(next_line) + ")", re.M)
                                    revised[index], count = block.subn("", revised[index])
                                    self.assertEqual(count, 1)
                            if module == "torii_http":
                                # Only the frame proof between the original genesis
                                # request and its byte-for-byte assertion may differ.
                                frame = re.compile(
                                    r"(?<=    let n = block_subscription\(1, &mut out\);\n)"
                                    r"    proof \{\n(?:        assert [^;{}\n]+;\n)+    \}\n"
                                    r"(?=    assert n == Some\(49\) && out == original;)", re.M)
                                self.assertEqual(sum(len(frame.findall(body)) for body in revised), 1)
                                revised = [frame.sub("", body) for body in revised]
                            if module == "block_entries":
                                loop = "    while i < 8\n        invariant i <= 8\n"
                                facts = (
                                    "        invariant !entries.failed && entries.count == 0"
                                    " && entries.tree == iroha_merkle::empty_frontier()\n"
                                    "        invariant if i < 8 { entries.part == Part::Count && entries.used == i }\n"
                                    "            else { entries.part == Part::ItemLength && entries.used == 0 }\n"
                                )
                                self.assertEqual(revised[0].count(loop + facts), 1)
                                revised[0] = revised[0].replace(loop + facts, loop)
                            if module == "resource_names":
                                loop = "        while j < size\n"
                                guarded = loop + "            invariant join <= j\n"
                                self.assertEqual(sum(body.count(guarded) for body in revised), 1)
                                revised = [body.replace(guarded, loop) for body in revised]
                            if module == "signed_payload":
                                # The test still constructs the same bytes, checks the same result
                                # and makes both original invalid edits. Only proof steps may differ.
                                hints = (
                                    "        invariant i % 2 == 0\n"
                                    "        invariant 10 <= i\n"
                                    "        invariant signature_header(data)\n"
                                    "        invariant element_lengths(data, (i as int - 10) / 2)\n"
                                    "        invariant signature_bytes(data, [0u8; 64])\n"
                                )
                                self.assertEqual(sum(body.count(hints) for body in revised), 1)
                                block = re.compile(r"^ +proof \{[^{}]*\}\n", re.M)
                                self.assertEqual(sum(len(block.findall(body)) for body in revised), 4)
                                revised = [block.sub("", body.replace(hints, "")) for body in revised]
                            if name == "hex":
                                # Only the two calls proving the single-byte inverse may be added.
                                for line in ("        proof { pair_value(byte, pair, LetterCase::Lower); }\n",
                                             "        proof { round_trip(byte, pair, back, err); }\n"):
                                    self.assertEqual(sum(body.count(line) for body in revised), 1)
                                    revised = [body.replace(line, "") for body in revised]
                            if name == "itoa":
                                # The calls, literals, and every original assertion must survive.
                                # Only snapshots and calls to these proof lemmas may be added.
                                proof_line = re.compile(
                                    r"^    (?:ghost let (?:old_unsigned|old_signed|old_min|old_max|previous)"
                                    r" = (?:max|minimum|maximum);|proof \{ (?:exact|extended|negative_too_long)"
                                    r"\([^;{}\n]*\); \})\n", re.M)
                                revised = [proof_line.sub("", body) for body in revised]
                            self.assertEqual(revised, test.findall(before))
                        else:
                            for declaration in signature.finditer(after):
                                contract = after[declaration.end():].split(";", 1)[0]
                                if module == "iroha_hash" and declaration[1] == "hash_prefix":
                                    self.assertEqual(contract.strip(), "requires used <= bytes.len()\n    ensures result[31] % 2 == 1")
                                elif module == "sm3" and declaration[1] == "digest":
                                    # Only full bytes representable by the 64-bit bit count.
                                    limit = (2**64 - 1) // 8
                                    self.assertEqual(contract.strip(), f"requires data.len() <= {limit}\n"
                                                     "    ensures result == finished(appended(EMPTY, data, 0, data.len()))")
                                else:
                                    self.assertNotRegex(contract, r"(?m)^\s*requires\b")
                            self.check_example_pairs(after, len(original))

    def test_services_export_keeps_legacy_consumers_on_the_original_library(self):
        root = Path(checkout.__file__).resolve().parent
        packages = checkout.load_export_sources(root)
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
        packages = checkout.load_export_sources(root)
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
        packages = checkout.load_export_sources(root)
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
                if name in ("iroha_observer_store", "tempfile"):
                    driver = new / name / "conformance"
                    caps = tomllib.loads((driver / "Kamotsu.toml").read_text())["capabilities"]
                    self.assertTrue(caps["alloc"])
                    self.assertEqual(caps.get("io", False), name == "iroha_observer_store")
                if name == "getrandom":
                    for word in ("u32", "u64"):
                        self.assertIn(f"random_{word}() -> Option<{word}>", before.read_text())
                        self.assertIn(f"random_{word}() -> Result<{word}, i64>", after.read_text())

    def test_configuration_exports_keep_services_opt_in(self):
        root = Path(__file__).resolve().parent
        packages = checkout.load_export_sources(root)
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
                         {"alloc": True, "fs": True, "io": True, "env": True})

    def test_changed_patch_is_refused_before_export(self):
        self.write_sources()
        (self.root / "patches").mkdir()
        (self.root / "patches/test.patch").write_bytes(b"changed")
        with (self.root / "sources.toml").open("a") as f:
            f.write(f'[release.byteorder]\npatch = "test.patch"\npatch_sha256 = "{"a"*64}"\nsha256 = "{"b"*64}"\n')
        with self.assertRaisesRegex(ValueError, "patch SHA-256"):
            checkout.release_patches(self.root, checkout.load_sources(self.root))

    def test_checkout_also_fetches_the_commit_behind_an_export(self):
        upstream = self.root / "upstream"
        upstream.mkdir()
        checkout.git(upstream, "init", "--object-format=sha1")
        identity = ("-c", "user.name=test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false")
        commits = []
        for text in ("old", "new"):
            (upstream / "Kamotsu.toml").write_text(f'[package]\nname = "byteorder"\nversion = "{text}"\n')
            checkout.git(upstream, "add", ".")
            checkout.git(upstream, *identity, "commit", "-m", text)
            commits.append(({**self.pin, "revision": checkout.git(upstream, "rev-parse", "HEAD").decode().strip(),
                             "sha256": checkout.source_digest(upstream)}))
        old, new = commits
        offline = {"GIT_ALLOW_PROTOCOL": "file", "GIT_CONFIG_COUNT": "1",
                   "GIT_CONFIG_KEY_0": f"url.{upstream.as_uri()}.insteadOf", "GIT_CONFIG_VALUE_0": self.pin["url"]}
        libraries, exported = self.root / "libraries", self.root / "exported"
        libraries.mkdir()
        exported.mkdir()
        with patch.dict(os.environ, offline):
            # A checkout made before the pin moved gains the older commit on the next run.
            checkout.checkout(libraries, "byteorder", new, False)
            with self.assertRaisesRegex(ValueError, "lacks export commit"):
                checkout.export_package(libraries, exported, "byteorder", old, None)
            fields = "".join(f'{key} = "{value}"\n' for key, value in old.items())
            (libraries / checkout.EXPORT_SOURCES).write_text(f"[libraries.byteorder]\n{fields}")
            checkout.checkout(libraries, "byteorder", new, True)
            self.assertFalse(checkout.has_commit(libraries / "byteorder", old["revision"]))
            checkout.checkout(libraries, "byteorder", new, False)
            pins = checkout.load_export_sources(libraries)
            checkout.export_package(libraries, exported, "byteorder", pins["byteorder"], None)
        self.assertIn('"old"', (exported / "byteorder/Kamotsu.toml").read_text())
        self.assertIn('"new"', (libraries / "byteorder/Kamotsu.toml").read_text())
        checkout.verify(libraries / "byteorder", "byteorder", new)

    def test_every_export_commit_belongs_to_a_catalogued_repository(self):
        root = Path(checkout.__file__).resolve().parent
        current, exports = checkout.load_sources(root), checkout.load_export_sources(root)
        self.assertEqual({name: pin["url"] for name, pin in current.items()},
                         {name: pin["url"] for name, pin in exports.items()})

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
