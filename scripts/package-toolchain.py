#!/usr/bin/env python3
"""Build a relocatable Makoto distribution from this checkout. Requires Python 3.11+."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[1]
# The download generation is independent of the toolchain version in package manifests.
DISTRIBUTION_VERSION = "0.1.0-proof-compiler.3"  # Keep in sync with site/makoto-lang.org/install.sh.
TARGETS = [
    "aarch64-apple-darwin",
    "x86_64-apple-darwin",
    "aarch64-unknown-linux-musl",
    "x86_64-unknown-linux-musl",
]


def build(target):
    # Consume Cargo's actual output paths, including when a shared target directory is in use.
    env = os.environ.copy()
    if target.endswith("-linux-musl"):
        # Both musl targets ship a self-contained libc. Rust's bundled LLD also works on macOS.
        env[f"CARGO_TARGET_{target.upper().replace('-', '_')}_LINKER"] = "rust-lld"
    cargo_home = Path(env.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join([
        f"--remap-path-prefix={ROOT}=/makoto",
        f"--remap-path-prefix={cargo_home}=/cargo",
        "-Cstrip=symbols",
    ])
    result = subprocess.run(
        ["cargo", "build", "--locked", "--release", "--target", target,
         "--features", "saniwa/installed-layout,makoto-cgen/installed-layout",
         "--bin", "kamotsu", "--bin", "makotoc",
         "--message-format=json-render-diagnostics"],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True, check=True,
    )
    programs = {}
    build_outputs = {}
    for line in result.stdout.splitlines():
        msg = json.loads(line)
        if msg.get("reason") == "build-script-executed":
            build_outputs[msg["package_id"]] = Path(msg["out_dir"])
        if msg.get("reason") == "compiler-artifact" and msg.get("executable"):
            programs[msg["target"]["name"]] = msg
    files = [(Path(programs[name]["executable"]), f"bin/{name}", 0o755) for name in ["kamotsu", "makotoc"]]
    inventory = build_outputs[programs["kamotsu"]["package_id"]] / "toolchain_sources.json"
    return files, inventory


def package(target, directory, include_source=False):
    files, inventory = build(target)
    files.append((ROOT / "LICENSE", "LICENSE", 0o644))
    formal = ROOT / "formal/saniwa"
    sources = [formal / name for name in [
        "Exporter.lean", "Frontend.lean", "Replay.lean", "lakefile.toml",
        "lake-manifest.json", "lean-toolchain",
    ]]
    sources.extend(sorted((formal / "Saniwa").rglob("*.lean")))
    for source in sources:
        files.append((source, f"share/makoto/formal/saniwa/{source.relative_to(formal)}", 0o644))

    write_archive(files, directory / f"makoto-{target}.tar.gz")
    if include_source:
        package_source(inventory, directory)


def package_source(inventory, directory):
    # Capture the bytes identified by this build, including inputs outside the Rust crates.
    prefix = "makoto-compiler-source/"
    files = [(ROOT / "LICENSE", prefix + "LICENSE", 0o644),
             (Path(__file__), prefix + "scripts/package-toolchain.py", 0o755)]
    with tempfile.TemporaryDirectory() as temp:
        inventory_copy = Path(temp) / "compiler-inventory.json"
        inventory_copy.write_bytes(inventory.read_bytes())
        files.append((inventory_copy, prefix + inventory_copy.name, 0o644))
        for index, (name, digest) in enumerate(json.loads(inventory_copy.read_bytes())):
            if name == "rustc":
                continue
            data = (ROOT / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"compiler input changed since the build: {name}")
            copy = Path(temp) / str(index)
            copy.write_bytes(data)
            files.append((copy, prefix + name, 0o644))
        write_archive(sorted(files, key=lambda entry: entry[1]), directory / "makoto-compiler-source.tar.gz")


def write_archive(files, archive):
    directory = archive.parent
    directory.mkdir(parents=True, exist_ok=True)
    # Normalize timestamps, modes and ownership.
    with tempfile.TemporaryDirectory(dir=directory) as stage:
        candidate = Path(stage) / archive.name
        with candidate.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode="w|", format=tarfile.USTAR_FORMAT) as tar:
                for path, name, mode in files:
                    info = tarfile.TarInfo(name)
                    info.mode = mode
                    info.size = path.stat().st_size
                    with path.open("rb") as src:
                        tar.addfile(info, src)
        with candidate.open("rb") as src:
            checksum = hashlib.file_digest(src, "sha256").hexdigest()
        sidecar = Path(stage) / f"{archive.name}.sha256"
        sidecar.write_text(f"{checksum}  {archive.name}\n", encoding="ascii")
        candidate.replace(archive)
        sidecar.replace(directory / sidecar.name)
    print(f"{checksum}  {archive}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="+", choices=TARGETS)
    parser.add_argument("--output", type=Path, default=ROOT / f"site/makoto-lang.org/dist/v{DISTRIBUTION_VERSION}")
    parser.add_argument("--include-source", action="store_true", help="also bundle the exact compiler inputs and build recipe")
    args = parser.parse_args()
    for index, target in enumerate(args.targets):
        package(target, args.output, include_source=args.include_source and index == 0)
