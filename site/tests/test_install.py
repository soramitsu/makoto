"""Offline tests for the public, piped-shell installer."""

import hashlib
import io
import os
from pathlib import Path
import platform
import subprocess
import sys
import tarfile
import tempfile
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
            'case "$3" in https://makoto-lang-org.vercel.app/dist/v0.1.0/*) ;; *) exit 1 ;; esac\n'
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

    def package(self, label, tools=("kamotsu", "makotoc")):
        with tarfile.open(self.archive, "w:gz") as archive:
            for tool in tools:
                contents = f"#!/bin/sh\nprintf '{tool} {label}\\n'\n".encode()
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


def smoke_release(dist):
    """Install the native release in a fresh home and exercise the published quickstart."""
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, HOME=tmp, SHELL="/bin/bash")
        subprocess.run(["sh", INSTALLER, "--from-dir", dist], cwd=tmp, env=env, check=True)
        output = subprocess.check_output(
            ["bash", "-c", '. "$HOME/.bashrc"; kamotsu new hello && cd hello && kamotsu run'],
            cwd=tmp, env=env, text=True,
        )
        if "hello, world" not in output.splitlines():
            raise AssertionError(output)
        print(output, end="")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--dist":
        smoke_release(Path(sys.argv[2]).resolve(strict=True))
    else:
        unittest.main()
