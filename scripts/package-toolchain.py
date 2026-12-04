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
import tomllib


ROOT = Path(__file__).resolve().parents[1]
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
         "--features", "saniwa/installed-layout", "--bin", "kamotsu", "--bin", "makotoc",
         "--message-format=json-render-diagnostics"],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True, check=True,
    )
    programs = {}
    for line in result.stdout.splitlines():
        msg = json.loads(line)
        if msg.get("reason") == "compiler-artifact" and msg.get("executable"):
            programs[msg["target"]["name"]] = Path(msg["executable"])
    return [(programs[name], f"bin/{name}", 0o755) for name in ["kamotsu", "makotoc"]]


def package(target, directory):
    files = build(target)
    files.append((ROOT / "LICENSE", "LICENSE", 0o644))
    formal = ROOT / "formal/saniwa"
    sources = [formal / name for name in [
        "Exporter.lean", "Frontend.lean", "Replay.lean", "lakefile.toml",
        "lake-manifest.json", "lean-toolchain",
    ]]
    sources.extend(sorted((formal / "Saniwa").rglob("*.lean")))
    for source in sources:
        files.append((source, f"share/makoto/formal/saniwa/{source.relative_to(formal)}", 0o644))

    directory.mkdir(parents=True, exist_ok=True)
    archive = directory / f"makoto-{target}.tar.gz"
    # Normalize timestamps, modes and ownership. Names refer only to the installed layout.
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
    version = tomllib.loads((ROOT / "Cargo.toml").read_text())["workspace"]["package"]["version"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="+", choices=TARGETS)
    parser.add_argument("--output", type=Path, default=ROOT / f"site/makoto-lang.org/dist/v{version}")
    args = parser.parse_args()
    for target in args.targets:
        package(target, args.output)
