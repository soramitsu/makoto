"""The TLS fixture package and the compiler calls the provider checks share."""

import errno
import json
import os
from pathlib import Path
import shutil
import subprocess

FIXTURE = Path(__file__).resolve().parents[1] / "windows-crypto/tls"
VARIABLE = "MAKOTO_UNIX_CRYPTO"
RECIPES = {
    "arm64-apple-macos": "cc-macos-arm64/3",
    "aarch64-unknown-linux-musl": "cc-linux-arm64-musl/3",
    "x86_64-unknown-linux-musl": "cc-linux-x86_64-musl/3",
}
BUILD = ("build", "--release", "--unreviewed")


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def package(directory):
    """A copy of the package. It names ENOBUFS by its Linux number, as Windows does."""
    copy = directory / "tls"
    shutil.copytree(FIXTURE, copy, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    source = copy / "src/main.mkt"
    text = source.read_text("utf-8")
    require(text.count("small != -105") == 1, "the fixture changed")
    source.write_text(text.replace("small != -105", f"small != -{errno.ENOBUFS}"), "utf-8")
    return copy


def compiler(kamotsu, root, provider):
    """Call `kamotsu` on `root` with `provider`, or without one when `absent`."""
    def run(*args, absent=False, failure=None):
        env = {**os.environ, VARIABLE: str(provider), "KAMOTSU_EVIDENCE_CACHE": str(root.parent / "evidence")}
        if absent:
            del env[VARIABLE]
        result = subprocess.run([kamotsu, "--message-format", "json", *args], cwd=root, env=env,
                                capture_output=True, timeout=3600, input=b"")
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        errors = [row for row in rows if row["kind"] == "diagnostic" and row["severity"] == "error"]
        codes = {row["code"] for row in errors}
        detail = (args, result.returncode, errors, result.stderr[-1000:])
        if failure:
            require(result.returncode != 0 and set(failure) <= codes, detail)
        else:
            require(result.returncode == 0, detail)
        return {row["kind"]: row for row in rows}
    return run


def released(root, record):
    """The certificate and the executable of a `release` record."""
    generation = root / record["generation"]
    return generation / "tls.ofuda", generation / "tls"
