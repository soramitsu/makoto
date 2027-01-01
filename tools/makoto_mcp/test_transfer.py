"""Exercise the local Makoto server through an MCP client's stdio transport."""

import asyncio
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
from mcp import Client, StdioServerParameters


SERVER = Path(__file__).resolve().with_name("server.py")
ROOT = SERVER.parents[2]
TRANSFER = ROOT / "examples" / "transfer"
XCODE_CLANG = Path(
    "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/bin/clang"
)


class TransferTools(unittest.IsolatedAsyncioTestCase):
    @classmethod
    def setUpClass(cls):
        # The certificate records the toolchain build. Keep one copy of both
        # programs and of those they start for the run, including when another
        # build replaces target/makoto.
        frozen = tempfile.TemporaryDirectory(prefix="makoto-mcp-bin-")
        cls.addClassCleanup(frozen.cleanup)
        cls.bin_dir = Path(frozen.name) / "bin"
        cls.bin_dir.mkdir()
        source = Path(os.environ.get("MAKOTO_BIN_DIR", ROOT / "target/makoto/bin")).resolve()
        for name in ("kamotsu", "makotoc"):
            shutil.copy2(source / name, cls.bin_dir / name)
        shutil.copytree(source.parent / "libexec", Path(frozen.name) / "libexec")

    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="makoto-mcp-transfer-")
        self.addCleanup(temporary.cleanup)
        self.workspace = Path(temporary.name)
        self.package = self.workspace / "transfer"
        shutil.copytree(TRANSFER, self.package, ignore=shutil.ignore_patterns("target"))

    def client(self, bin_dir=None):
        return Client(StdioServerParameters(
            command=sys.executable,
            args=["-B", str(SERVER), "--workspace", str(self.workspace), "--bin-dir", str(bin_dir or self.bin_dir)],
            env={"KAMOTSU_EVIDENCE_CACHE": str(self.workspace / "evidence-cache"), "KAMOTSU_JOBS": "2"},
        ))

    async def records(self, client, name, *, exit_code=0, **arguments):
        result = await client.call_tool(name, {"package": "transfer", **arguments}, read_timeout_seconds=240)
        self.assertEqual(result.is_error, exit_code != 0, result.content)
        output = result.structured_content
        self.assertIsInstance(output, dict, result.content)
        self.assertEqual(output["exit_code"], exit_code, output)
        self.assertIsInstance(output["stderr"], str)
        self.assertTrue(output["records"], output)
        for record in output["records"]:
            self.assertEqual(record["schema"], "makoto.kamotsu.message.v0")
        return output["records"]

    async def test_check_inspect_and_measure(self):
        lock = self.package / "Kamotsu.lock"
        original = lock.read_bytes()
        async with self.client() as client:
            tools = await client.list_tools()
            self.assertCountEqual(
                [tool.name for tool in tools.tools],
                ["check", "review", "compat", "list_obligations", "explain", "proof_coverage", "verify"],
            )
            checked = await self.records(client, "check")
            self.assertEqual([r["package"] for r in checked if r["kind"] == "check"], ["transfer"])

            listed = await self.records(client, "list_obligations")
            goals = [r for r in listed if r["kind"] == "obligation"]
            self.assertEqual(len({goal["id"] for goal in goals}), 28)
            goal = goals[0]
            explained = await self.records(client, "explain", obligation_id=goal["id"])
            self.assertEqual(
                [(r["id"], r["goal"]) for r in explained if r["kind"] == "explain"],
                [(goal["id"], goal["goal"])],
            )
            self.assertTrue(any(goal["claim"] in r["text"] for r in explained if r["kind"] == "text"))

            measured = await self.records(client, "proof_coverage")
            coverage, = [r for r in measured if r["kind"] == "proof-coverage"]
            self.assertEqual((coverage["replayed"], coverage["total"], coverage["open"]), (28, 28, 0))
            self.assertEqual([o["id"] for o in coverage["obligations"]], [g["id"] for g in goals])
            unknown = await self.records(client, "explain", obligation_id="main::missing#1", exit_code=1)
            self.assertIn("K0602", [r["code"] for r in unknown if r["kind"] == "diagnostic"])
        self.assertEqual(lock.read_bytes(), original)

    async def test_review_pin_and_directional_compatibility(self):
        baseline = self.workspace / "approved"
        shutil.copytree(self.package, baseline)
        lock = (baseline / "Kamotsu.lock").read_bytes()
        async with self.client() as client:
            records = await self.records(client, "review", package="approved")
            review, = [r for r in records if r["kind"] == "review"]
            pin = review["digest"]
            self.assertEqual(review["subject"]["interfaces"][0]["module"], "bank")
            await self.records(client, "check", expected_review=pin)
            same = await self.records(client, "compat", baseline="approved")
            self.assertEqual([r["verdict"] for r in same if r["kind"] == "compat"], ["compatible"])

            for filename, before, after in (
                ("bank.mkt", "from < amount", "from <= amount"),
                ("bank.spec.mkt", "old(from) >= amount", "old(from) > amount"),
            ):
                path = self.package / "src" / filename
                original = path.read_text()
                self.assertEqual(original.count(before), 1)
                path.write_text(original.replace(before, after))
            refused = await self.records(client, "check", expected_review=pin, exit_code=1)
            self.assertIn("O0915", [r["code"] for r in refused if r["kind"] == "diagnostic"])
            changed = await self.records(client, "compat", baseline="approved", exit_code=1)
            comparison, = [r for r in changed if r["kind"] == "compat"]
            self.assertEqual(comparison["verdict"], "incompatible")
            self.assertEqual(comparison["interface_changes"][0]["module"], "bank")
            self.assertIn("old(from) >= amount", comparison["counterexample"]["old_clause"])

            for tool, extras in (("review", {"write": "payload"}), ("check", {"expected_review": "invalid"})):
                result = await client.call_tool(tool, {"package": "transfer", **extras})
                self.assertTrue(result.is_error)
                self.assertIsNone(result.structured_content)

        self.assertFalse((self.package / "payload").exists())
        for root in (baseline, self.package):
            self.assertFalse((root / "target/kamotsu/compat").exists())
            self.assertEqual((root / "Kamotsu.lock").read_bytes(), lock)

    async def test_verify_refuses_invalid_certificate(self):
        (self.package / "invalid.ofuda").write_bytes(b"{}")
        (self.package / "artifact").write_bytes(b"")
        async with self.client() as client:
            wrong_argument = await client.call_tool("verify", {
                "package": "transfer", "ofuda": "invalid.ofuda", "artifact": "artifact", "polciy": "strict.toml",
            })
            self.assertTrue(wrong_argument.is_error)
            self.assertIn("polciy", wrong_argument.content[0].text)
            refused = await self.records(client, "verify", ofuda="invalid.ofuda", artifact="artifact", exit_code=1)
            self.assertTrue(any(r["kind"] == "diagnostic" and r["severity"] == "error" for r in refused))

    async def test_workspace_boundary(self):
        link = self.package / "external.ofuda"
        link.symlink_to(TRANSFER / "Kamotsu.lock")
        (self.workspace / "outside").symlink_to(TRANSFER, target_is_directory=True)
        async with self.client() as client:
            for tool, arguments in [
                ("check", {"package": str(TRANSFER)}),
                ("compat", {"package": "transfer", "baseline": "outside"}),
                ("compat", {"package": "outside", "baseline": "transfer"}),
                ("verify", {"package": "transfer", "ofuda": link.name, "artifact": "artifact"}),
                ("verify", {"package": "transfer", "ofuda": "a.ofuda", "artifact": "a", "reviews": "../outside"}),
            ]:
                with self.subTest(tool=tool):
                    result = await client.call_tool(tool, arguments)
                    self.assertTrue(result.is_error)
                    self.assertIn("workspace", result.content[0].text)

    @unittest.skipUnless(os.name == "posix", "the fixture CLI uses a POSIX shell")
    async def test_verify_preserves_source_only_outcome(self):
        # The real verifier emits this result when its native build tools are
        # unavailable. Exercise it on hosts that do have those tools as well.
        bin_dir = self.workspace / "partial-verifier"
        bin_dir.mkdir()
        (bin_dir / "makotoc").symlink_to(self.bin_dir / "makotoc")
        verifier = bin_dir / "kamotsu"
        verifier.write_text(
            "#!/bin/sh\n"
            """echo '{"schema":"makoto.kamotsu.message.v0","kind":"verify","outcome":"source-proof replay passed"}'\n"""
            "exit 4\n"
        )
        verifier.chmod(0o755)
        async with self.client(bin_dir) as client:
            records = await self.records(client, "verify", ofuda="transfer.ofuda", artifact="transfer", exit_code=4)
            self.assertEqual([record["outcome"] for record in records], ["source-proof replay passed"])

    @unittest.skipUnless(
        platform.system() == "Darwin" and platform.machine() == "arm64" and XCODE_CLANG.is_file(),
        "the transfer executable release requires Apple silicon and Xcode",
    )
    async def test_verify_release(self):
        build = await asyncio.to_thread(
            subprocess.run,
            [self.bin_dir / "kamotsu", "build", "--release", "--native-proofs", "--unreviewed"],
            cwd=self.package, capture_output=True, text=True, timeout=240,
        )
        self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        files = {"ofuda": "target/release/transfer.ofuda", "artifact": "target/release/transfer"}
        lock = self.package / "Kamotsu.lock"
        original = lock.read_bytes()
        async with self.client() as client:
            records = await self.records(client, "review")
            pin, = [r["digest"] for r in records if r["kind"] == "review"]
            unsigned = await self.records(client, "verify", **files, expected_review=pin, exit_code=1)
            self.assertIn("O0915", [r["code"] for r in unsigned if r["kind"] == "diagnostic"])
            wrong = await self.records(client, "verify", **files, expected_review="sha256:" + "0" * 64, exit_code=1)
            self.assertIn("O0915", [r["code"] for r in wrong if r["kind"] == "diagnostic"])

            # Only the test fixture signs. The MCP tools only inspect and verify.
            export = await asyncio.to_thread(
                subprocess.run,
                [self.bin_dir / "kamotsu", "review", "--write", "payload.json"],
                cwd=self.package, capture_output=True, text=True, timeout=240,
            )
            self.assertEqual(export.returncode, 0, export.stdout + export.stderr)
            signer = Ed25519PrivateKey.generate()
            public = signer.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex()
            (self.package / "review.toml").write_text(
                f"[specification]\nreview_attestations = 1\nreviewers = ['ed25519:{public}']\n"
            )
            approvals = self.package / "approvals"
            approvals.mkdir()
            signed = dict(files, policy="review.toml", reviews="approvals", expected_review=pin)
            missing = await self.records(client, "verify", **signed, exit_code=1)
            self.assertIn("O0915", [r["code"] for r in missing if r["kind"] == "diagnostic"])
            (approvals / f"{public}.sig").write_bytes(signer.sign((self.package / "payload.json").read_bytes()))
            approved = await self.records(client, "verify", **signed)
            self.assertEqual([r["digest"] for r in approved if r["kind"] == "review-verified"], [pin])

            # Kamotsu locates the bundle beside the presented certificate. Only
            # the alias has matching evidence; the symlink target stands alone.
            release = self.package / "target/release"
            shutil.copyfile(release / "transfer.ofuda", release / "lone-cert.ofuda")
            (release / "alias.ofuda").symlink_to("lone-cert.ofuda")
            await asyncio.to_thread(shutil.copytree, release / "transfer.evidence", release / "alias.evidence")
            alias = await self.records(client, "verify", ofuda="target/release/alias.ofuda", artifact=files["artifact"], policy="review.toml", reviews="approvals")
            self.assertEqual([r["outcome"] for r in alias if r["kind"] == "verify"], ["accepted"])

            (self.package / "stricter.toml").write_text("[specification]\npositive_examples = 3\n"
                                                        f"reviewers = ['ed25519:{public}']\n")
            refused = await self.records(client, "verify", **files, policy="stricter.toml", reviews="approvals", exit_code=1)
            self.assertIn("O0913", [r["code"] for r in refused if r["kind"] == "diagnostic"])

            with (self.package / files["artifact"]).open("ab") as artifact:
                artifact.write(b"\x00")
            refused = await self.records(client, "verify", **signed, exit_code=1)
            self.assertIn("K0403", [r["code"] for r in refused if r["kind"] == "diagnostic"])
        self.assertEqual(lock.read_bytes(), original)


if __name__ == "__main__":
    unittest.main()
