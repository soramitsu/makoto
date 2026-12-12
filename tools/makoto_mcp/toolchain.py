"""Run the installed Makoto tools and return their versioned CLI records."""

import asyncio
import json
import os
from pathlib import Path
import re
import signal
import tempfile


REVIEW_DIGEST = r"^sha256:[0-9a-f]{64}$"


def _invalid_constant(value: str):
    raise ValueError(f"{value} is not a JSON value")


def _records(output: bytes) -> list[dict]:
    records = []
    for number, line in enumerate(output.splitlines(), 1):
        try:
            record = json.loads(line.decode("utf-8"), parse_constant=_invalid_constant)
        except ValueError as error:
            raise ValueError(f"Invalid Makoto JSON on stdout line {number}: {error}") from error
        if (
            not isinstance(record, dict)
            or record.get("schema") != "makoto.kamotsu.message.v0"
            or not isinstance(record.get("kind"), str)
        ):
            raise ValueError(f"Expected a Makoto CLI message on stdout line {number}")
        records.append(record)
    return records


class Toolchain:
    def __init__(self, workspace: Path, bin_dir: Path):
        self.workspace = workspace.resolve(strict=True)
        self.bin_dir = bin_dir.resolve(strict=True)
        for directory in (self.workspace, self.bin_dir):
            if not directory.is_dir():
                raise NotADirectoryError(str(directory))

    def _path(self, base: Path, value: str | None, name: str) -> Path:
        if not isinstance(value, str) or not value:
            raise ValueError(f"{name} must be a nonempty path")
        presented = base / value
        resolved = presented.resolve()
        if not resolved.is_relative_to(self.workspace):
            raise ValueError(f"{name} must be inside the configured workspace")
        if name == "ofuda":
            # The CLI derives <stem>.evidence from the supplied certificate name.
            parent = presented.parent.resolve()
            if not parent.is_relative_to(self.workspace):
                raise ValueError("ofuda directory must be inside the configured workspace")
            return parent / presented.name
        return resolved

    def _directory(self, base: Path, value: str | None, name: str) -> Path:
        directory = self._path(base, value, name)
        if not directory.is_dir():
            raise NotADirectoryError(f"{name} must be a directory: {directory}")
        return directory

    async def run(
        self,
        tool: str,
        package: str,
        *,
        obligation_id: str | None = None,
        ofuda: str | None = None,
        artifact: str | None = None,
        policy: str | None = None,
        expected_review: str | None = None,
        reviews: str | None = None,
        baseline: str | None = None,
    ) -> dict:
        package_dir = self._directory(self.workspace, package, "package")
        if tool != "explain" and obligation_id is not None:
            raise ValueError("Only explain takes an obligation_id")
        if tool != "verify" and any(value is not None for value in (ofuda, artifact, policy, reviews)):
            raise ValueError("Only verify takes ofuda, artifact, policy or reviews paths")
        if tool != "compat" and baseline is not None:
            raise ValueError("Only compat takes a baseline")
        if expected_review is not None:
            if tool not in ("check", "verify"):
                raise ValueError("Only check and verify take an expected_review")
            if not isinstance(expected_review, str) or not re.fullmatch(REVIEW_DIGEST, expected_review):
                raise ValueError("expected_review must be a sha256 digest returned by review")

        executable = self.bin_dir / "kamotsu"
        match tool:
            case "check" | "review":
                arguments = [tool]
            case "compat":
                old = self._directory(self.workspace, baseline, "baseline")
                # Never publish comparison certificates in a user's checkout.
                # Keep the directory alive until the process has exited, even on cancellation.
                with tempfile.TemporaryDirectory(prefix="makoto-mcp-compat-") as directory:
                    arguments = ["compat", "--from", str(old), "--to", str(package_dir), "--cert-dir", directory]
                    return await self._invoke(executable, arguments, package_dir)
            case "list_obligations":
                executable = self.bin_dir / "makotoc"
                arguments = ["obligations"]
            case "explain":
                # Kamotsu recognizes global flags and these two words even after the command.
                if (
                    not isinstance(obligation_id, str)
                    or not obligation_id.strip()
                    or obligation_id.startswith("-")
                    or obligation_id in ("help", "version")
                ):
                    raise ValueError("Expected an obligation ID from list_obligations")
                arguments = ["explain", obligation_id]
            case "proof_coverage":
                arguments = ["proof-coverage"]
            case "verify":
                arguments = ["verify"]
                for name, value in (("ofuda", ofuda), ("artifact", artifact), ("policy", policy)):
                    if name == "policy" and value is None:
                        continue
                    path = self._path(package_dir, value, name)
                    if path.exists() and not path.is_file():
                        raise ValueError(f"{name} must refer to a regular file")
                    if name == "policy":
                        arguments.append("--policy")
                    arguments.append(str(path))
                if reviews is not None:
                    arguments.extend(["--reviews", str(self._directory(package_dir, reviews, "reviews"))])
            case _:
                raise ValueError(f"Unknown Makoto tool: {tool}")

        if expected_review is not None:
            arguments.extend(["--expect-review", expected_review])
        return await self._invoke(executable, arguments, package_dir)

    @staticmethod
    async def _invoke(executable: Path, arguments: list[str], package_dir: Path) -> dict:
        process = await asyncio.create_subprocess_exec(
            executable,
            "--message-format",
            "json",
            *arguments,
            cwd=package_dir,
            stdin=asyncio.subprocess.DEVNULL,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
            start_new_session=os.name == "posix",
        )
        # Keep a single reader alive through cancellation so descendants cannot wedge
        # the subprocess transport by leaving full pipes behind.
        communication = asyncio.create_task(process.communicate())
        try:
            stdout, stderr = await asyncio.shield(communication)
        except asyncio.CancelledError:
            try:
                if os.name == "posix":
                    os.killpg(process.pid, signal.SIGKILL)
                elif process.returncode is None:
                    process.kill()
            except ProcessLookupError:
                pass
            await communication
            raise

        records = _records(stdout)
        if process.returncode == 0 and not records:
            raise ValueError(f"{executable.name} exited successfully without a Makoto CLI message")
        return {
            "exit_code": process.returncode,
            "records": records,
            "stderr": stderr.decode("utf-8", errors="replace"),
        }
