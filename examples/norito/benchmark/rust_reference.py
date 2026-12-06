"""Identify the Iroha Norito source tree and release rlib used by the typed benchmark."""
import hashlib
import os
import re
import subprocess


def rust_sources(iroha):
    """Hash the Rust crate's tracked and unignored input files in Git path order."""
    paths = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--",
         "crates/norito"], cwd=iroha
    )
    digest = hashlib.sha256()
    for name in sorted(filter(None, paths.split(b"\0"))):
        path = iroha / os.fsdecode(name)
        if path.is_file():
            with path.open("rb") as source:
                digest.update(name + b"\0" + hashlib.file_digest(source, "sha256").digest())
    return digest.hexdigest()


def checkout_id(iroha):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=iroha, text=True).strip()


def check_reference(build_log, iroha, rlib):
    """Compare the original build log against the supplied live checkout and compiled archive."""
    text = build_log.read_text()
    source = re.findall(r"^Iroha ([a-f0-9]{40,64}); crates/norito source SHA-256 ([a-f0-9]{64})$", text, re.M)
    library = re.findall(r"^Rust Norito rlib SHA-256 ([a-f0-9]{64})$", text, re.M)
    compiler = re.findall(r"^rustc (\S+ \([^\n]+\))$", text, re.M)
    if len(source) != 1 or len(library) != 1 or len(compiler) != 1:
        raise ValueError("expected one Rust compiler, revision, source digest and rlib digest in the original build log")
    if "Rust crate sources changed during the build" in text:
        raise ValueError("Rust source tree changed during the benchmark build")
    revision, crate_sha = source[0]
    if revision != checkout_id(iroha) or crate_sha != rust_sources(iroha):
        raise ValueError("benchmark Rust revision or crates/norito sources differ from the supplied checkout")
    with rlib.open("rb") as archive:
        if archive.read(8) != b"!<arch>\n":
            raise ValueError("expected a compiled Rust library archive")
        archive.seek(0)
        if hashlib.file_digest(archive, "sha256").hexdigest() != library[0]:
            raise ValueError("benchmark Rust rlib differs from the supplied archive")
    return {"iroha_revision":revision, "crates_norito_sha256":crate_sha, "rlib_sha256":library[0],
            "rustc":compiler[0]}
