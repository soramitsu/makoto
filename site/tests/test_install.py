"""Test the piped-shell installer and optionally qualify a real toolchain archive."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import tomllib
import unittest


INSTALLER = Path(__file__).resolve().parents[1] / "makoto-lang.org/install.sh"


class InstallerTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.home = root / "home with spaces"
        self.home.mkdir()
        self.tools = root / "tools"
        self.tools.mkdir()
        self.dist = root / "dist"
        self.dist.mkdir()
        self.stub(
            "curl",
            'while [ "$1" != "-o" ]; do shift; done\n'
            'case "$3" in https://makoto-lang-org.vercel.app/dist/v0.1.0-proof-compiler.4/*) ;; *) exit 1 ;; esac\n'
            'cp "$TEST_DIST/${3##*/}" "$2"\n',
        )
        cpu = {"arm64": "aarch64", "aarch64": "aarch64", "x86_64": "x86_64"}[platform.machine()]
        os_target = {"Darwin": "apple-darwin", "Linux": "unknown-linux-musl"}[platform.system()]
        self.archive = self.dist / f"makoto-{cpu}-{os_target}.tar.gz"
        self.env = dict(
            os.environ, HOME=str(self.home), SHELL="/bin/bash", TEST_DIST=str(self.dist),
            PATH=f"{self.tools}:/usr/bin:/bin", ZDOTDIR=str(self.home),
            XDG_CONFIG_HOME=str(self.home / ".config"),
        )
        self.bin = self.home / ".makoto/bin"
        self.package("first")

    def stub(self, name, script):
        path = self.tools / name
        path.write_text("#!/bin/sh\nset -eu\n" + script)
        path.chmod(0o755)

    def package(self, label, tools=("kamotsu", "makotoc"), missing_proof_check=None):
        with tarfile.open(self.archive, "w:gz") as archive:
            for tool in tools:
                rejects = "false" if tool == missing_proof_check else "true"
                contents = textwrap.dedent(f"""\
                    #!/bin/sh
                    case "$1" in
                        new) mkdir -p "$2/src" ;;
                        --package|check)
                            if {rejects} && grep -q 'fn value' probe/src/main.mkt; then
                                printf 'error[K0201]: open obligation\\n' >&2
                                exit 1
                            fi
                            ;;
                        *) printf '{tool} {label}\\n' ;;
                    esac
                    """).encode()
                member = tarfile.TarInfo(f"bin/{tool}")
                member.size = len(contents)
                member.mode = 0o755
                archive.addfile(member, io.BytesIO(contents))
        digest = hashlib.sha256(self.archive.read_bytes()).hexdigest()
        self.archive.with_suffix(".gz.sha256").write_text(f"{digest}  {self.archive.name}\n")

    def install(self, *args, succeeds=True):
        result = subprocess.run(
            ["sh", "-s", "--", *args], env=self.env, input=INSTALLER.read_text(), text=True, capture_output=True,
        )
        self.assertEqual(result.returncode == 0, succeeds, result.stderr + result.stdout)
        return result

    def test_install_update_and_shell_path(self):
        profile = self.home / ".bash_profile"
        profile.write_text("# existing configuration")  # no trailing newline
        self.assertIn("kamotsu new hello", self.install().stdout)
        original = self.bin.resolve()
        self.assertTrue((original / "kamotsu").is_file())
        self.assertFalse((self.home / ".profile").exists())
        self.assertTrue(profile.read_text().startswith("# existing configuration\n"))
        self.archive.unlink()  # An up-to-date installation needs only the checksum.
        self.install()
        self.assertEqual(original, self.bin.resolve())
        self.assertEqual(profile.read_text().count("export PATH"), 1)
        self.assertEqual((self.home / ".bashrc").read_text().count("export PATH"), 1)
        self.package("second")
        self.install()
        self.assertNotEqual(original, self.bin.resolve())
        result = subprocess.check_output(
            ["bash", "-c", '. "$HOME/.bash_profile"; kamotsu --version; makotoc --help'],
            env=self.env, text=True,
        )
        self.assertEqual(result, "kamotsu second\nmakotoc second\n")

    def test_rejected_download_preserves_active_tools(self):
        self.install()
        original = self.bin.resolve()
        self.package("second")
        self.archive.write_bytes(b"truncated transfer")
        self.assertIn("checksum mismatch", self.install(succeeds=False).stderr)
        self.package("incomplete", tools=("kamotsu",))
        self.assertIn("could not run", self.install(succeeds=False).stderr)
        self.assertEqual(self.bin.resolve(), original)
        self.assertEqual(list(self.bin.parent.glob(".install.*")), [])

    def test_archive_requires_both_compilers_to_enforce_proofs(self):
        self.install()
        original = self.bin.resolve()
        for tool in ("kamotsu", "makotoc"):
            with self.subTest(tool=tool):
                self.package("missing enforcement", missing_proof_check=tool)
                self.assertIn("did not enforce compiler proofs", self.install(succeeds=False).stderr)
                self.assertEqual(self.bin.resolve(), original)

    def test_unsupported_host(self):
        self.stub("uname", 'printf "unknown\\n"\n')
        self.assertIn("no prebuilt toolchain", self.install(succeeds=False).stderr)
        self.assertFalse(self.bin.parent.exists())

    def test_preserves_existing_bin(self):
        self.bin.mkdir(parents=True)
        self.assertIn("already exists", self.install(succeeds=False).stderr)
        self.assertTrue(self.bin.is_dir())
        self.assertFalse(self.bin.is_symlink())

    def test_local_archive_and_zsh(self):
        self.stub("curl", "exit 42\n")
        self.env["SHELL"] = "/bin/zsh"
        config = self.home / "zsh config"
        self.env["ZDOTDIR"] = str(config)
        self.install("--from-dir", str(self.dist))
        self.assertIn(".makoto/bin", (config / ".zshrc").read_text())
        self.assertTrue((self.bin / "kamotsu").is_file())
        self.package("second")
        self.archive.write_bytes(b"corrupt archive")
        self.assertIn("checksum mismatch", self.install("--from-dir", str(self.dist), succeeds=False).stderr)

    def test_usage(self):
        self.assertIn("--from-dir", self.install("--help").stdout)
        for args in (("--from-dir",), ("--unknown",), ("--from-dir", "a", "b")):
            with self.subTest(args=args):
                self.assertIn("Usage:", self.install(*args, succeeds=False).stderr)
        self.assertFalse(self.bin.parent.exists())


def check_packaged_generator(kamotsu, home, env):
    """Resolve the catalog pin and replay both generated sources from the moved lock and store."""
    sys.path.insert(0, str(INSTALLER.parents[2] / "libraries"))
    from checkout import checkout, load_sources

    name = "iroha_pasta"
    pin = load_sources(INSTALLER.parents[2] / "libraries")[name]
    control = home / "consumer"
    control.mkdir()
    with tempfile.TemporaryDirectory(dir=home) as tmp:
        upstream = Path(tmp).resolve()
        checkout(upstream, name, pin, check=False)
        manifest = tomllib.loads((upstream / name / "Kamotsu.toml").read_text())
        version = manifest["package"]["version"]
        fields = {"name": name, "version": version, **pin}
        index = upstream / "index.toml"
        index.write_text('format = 1\nregistry = "catalog"\n[[packages]]\n' +
                         "".join(f"{k} = {json.dumps(v)}\n" for k, v in fields.items()))
        digest = subprocess.check_output([kamotsu, "registry", "digest", index],
                                         cwd=control, env=env, text=True).strip()
        fetched = subprocess.check_output(
            [kamotsu, "--message-format", "json", "fetch", "--index", index, "--root", name,
             "--version", "~0.1", "--expect-index", digest], cwd=control, env=env, text=True)
        record, = [r for r in map(json.loads, fetched.splitlines()) if r["kind"] == "fetch"]
        if record["packages"][name] != pin or record["registry"]["versions"] != {name: version}:
            raise AssertionError(fetched)

    moved = control.rename(home / "relocated")
    checked = subprocess.check_output(
        [kamotsu, "--message-format", "json", "generate", "--check"], cwd=moved,
        env={**env, "PATH": ""}, text=True)
    result, = [r for r in map(json.loads, checked.splitlines()) if r["kind"] == "generator"]
    if (result["outputs"] != ["src/vesta.mkt", "src/vesta.spec.mkt"]
            or result["tool_sha256"] != manifest["generator"]["tool_sha256"]):
        raise AssertionError(checked)
    print(f"Installed Kamotsu resolved {name}@{version} ({pin['revision']}) and replayed both Vesta files offline.")


def smoke_release(dist, check_registry=False):
    """Install the native release and test proof enforcement through the installed commands."""
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, HOME=tmp, SHELL="/bin/bash", ELAN_HOME=str(Path(tmp) / "no-lean"),
                   KAMOTSU_EVIDENCE_CACHE="off")
        subprocess.run(["sh", INSTALLER, "--from-dir", dist], cwd=tmp, env=env, check=True)
        output = subprocess.check_output(
            ["bash", "-c", '. "$HOME/.bashrc"; kamotsu new hello && cd hello && kamotsu run'],
            cwd=tmp, env=env, text=True,
        )
        if "hello, world" not in output.splitlines():
            raise AssertionError(output)
        print(output, end="")

        project = Path(tmp) / "hello"
        main = project / "src/main.mkt"
        bin_dir = Path(tmp) / ".makoto/bin"
        if check_registry:
            check_packaged_generator(bin_dir / "kamotsu", Path(tmp), env)
        main.write_text(textwrap.dedent("""\
            fn main() uses io {
                match read_byte() {
                    Some(_) => { print_str("byte"); },
                    None => { print_str("eof"); },
                };
            }
            """))
        for stream, expected in (("a", "byte"), ("", "eof")):
            result = subprocess.run(
                [bin_dir / "kamotsu", "run"], cwd=project, env=env,
                text=True, input=stream, capture_output=True, check=True,
            )
            if result.stdout != expected:
                raise AssertionError(result)
        print("Installed compiler verified and ran the input-byte and clean-EOF cases.")

        main.write_text("fn main() { assert 1 == 1; }\n")
        script_dir = project / "proofs/main"
        script_dir.mkdir(parents=True)
        stale_script = script_dir / "main.proof"
        stale_script.write_text(f"-- @goal main::main#d.postcondition.99 sha256:{'0' * 64}\ntrivial\n")
        manifest = project / "Kamotsu.toml"
        original_manifest = manifest.read_text()
        native_setting = 'proof_profile = "makoto-linear/3"'
        if original_manifest.splitlines().count(native_setting) != 1 or (project / "Kamotsu.lock").exists():
            raise AssertionError("expected an unlocked starter with the current native profile")
        manifest.write_text(original_manifest.replace(native_setting, ""))
        ordinary = subprocess.check_output(
            [bin_dir / "kamotsu", "--message-format", "json", "check"], cwd=project, env=env, text=True,
        )
        if not any(json.loads(line).get("message") == "proof replay accepted all 1 obligations (makoto-linear/3)"
                   for line in ordinary.splitlines()):
            raise AssertionError(ordinary)
        manifest.write_text(original_manifest.replace(native_setting, 'proof_profile = "saniwa/0.1"'))
        subprocess.run([bin_dir / "kamotsu", "proof-coverage"], cwd=project, env=env, check=True)
        obligations = subprocess.check_output(
            [bin_dir / "makotoc", "--message-format", "json", "obligations"],
            cwd=project, env=env, text=True,
        )
        records = [json.loads(line) for line in obligations.splitlines()]
        goals = [record["id"] for record in records if record["kind"] == "obligation"]
        if len(goals) != 1:
            raise AssertionError(obligations)
        subprocess.run([bin_dir / "kamotsu", "explain", goals[0]], cwd=project, env=env, check=True)
        subprocess.run([bin_dir / "kamotsu", "audit"], cwd=project, env=env, check=True)
        manifest.write_text(original_manifest)
        stale_script.unlink()

        # A valid program still needs a review for an ordinary release.
        result = subprocess.run(
            [bin_dir / "kamotsu", "build", "--release"], cwd=project, env=env, text=True, capture_output=True,
        )
        if result.returncode != 1 or "error[O0915]" not in result.stderr or (project / "target/release").exists():
            raise AssertionError(f"expected a refusal without specification review: {result}")

        # The local rehearsal must reach the proof checks without reviewer inputs.
        commands = [
            ("kamotsu", "check"), ("kamotsu", "build"), ("kamotsu", "build", "--release", "--unreviewed"),
            ("kamotsu", "run"), ("kamotsu", "test"), ("kamotsu", "test", "--native"),
            ("makotoc", "check"), ("makotoc", "emit-core"), ("makotoc", "emit-c"),
            ("makotoc", "emit-c", "--release"), ("makotoc", "run"),
        ]
        rejected = [
            ("a false contract", "K0201", """\
                fn main() -> u8
                    ensures result == 1
                    uses io
                {
                    print_str("this program must never run");
                    2
                }
                """),
            ("a public function without a sealed contract", "O0912", """\
                pub fn value() -> u8 { 2 }

                fn main() uses io {
                    print_str("this program must never run");
                }
                """),
        ]
        for description, code, source in rejected:
            main.write_text(textwrap.dedent(source))
            for tool, *args in commands:
                result = subprocess.run(
                    [bin_dir / tool, *args], cwd=project, env=env, text=True, capture_output=True,
                )
                if result.returncode != 1 or f"error[{code}]" not in result.stderr or result.stdout:
                    raise AssertionError(f"{description}, {tool} {args}: {result}")
            for output_path in ("target/debug/hello", "target/release"):
                if (project / output_path).exists():
                    raise AssertionError(f"the rejected program produced {output_path}")
            print(f"Installed compiler rejected {description} through {len(commands)} commands.")


if __name__ == "__main__":
    if "--dist" in sys.argv[1:]:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--dist", type=Path, required=True)
        parser.add_argument("--check-registry", action="store_true",
                            help="fetch the catalog-pinned iroha_pasta and test offline generator replay")
        args = parser.parse_args()
        smoke_release(args.dist.resolve(strict=True), args.check_registry)
    else:
        unittest.main()
