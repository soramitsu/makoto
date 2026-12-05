"""Compare Makoto hashes and permutations with locked Rust implementations."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]


def run(*command, cwd):
    return subprocess.check_output(command, cwd=cwd, text=True).splitlines()


def family(name):
    if name == "p1600":
        return "permutation"
    if name == "Blake2b":
        return "blake2"
    if name.startswith(("Sha3_", "Shake", "Keccak")):
        return "sha3"
    if name in ("Sha224", "Sha256"):
        return "sha2"
    return "sha512"


def case_body(name, length, size):
    """Supply dimensions only. Each implementation constructs and processes its own data."""
    kind = family(name)
    if kind == "permutation":
        return f"output::permutation({length})"
    body = f"let mut data = [0u8; {length}];\noutput::fill(&mut data, 0);\n"
    if kind == "sha2":
        function = "digest224" if name == "Sha224" else "digest"
        return body + f"let bytes = sha2::{function}(&data);\noutput::emit(&bytes);\ntrue"
    if name.startswith("Shake"):
        return body + f"sponge::shake(Algorithm::{name}, &data)"
    body += f"let mut bytes = [0u8; {size}];\n"
    if kind == "blake2":
        call = "blake2::blake2b(&data, &mut bytes)"
    else:
        call = f"{kind}::digest(Algorithm::{name}, &data, &mut bytes)"
    return body + f"let ok = {call};\noutput::emit(&bytes);\nok"


def write_package(root, kind, cases):
    dependency = {"permutation": "keccak", "sha512": "sha2"}.get(kind, kind)
    manifest = '[package]\nname = "vectors"\nversion = "0.1.0"\nedition = "2027"\n'
    manifest += '[toolchain]\nmakoto = "0.1.0"\n[capabilities]\nio = true\n[dependencies]\n'
    path = os.path.relpath(LIBRARIES / dependency, root.resolve())
    manifest += f"{dependency} = {{ path = {json.dumps(path, ensure_ascii=False)} }}\n"
    (root / "Kamotsu.toml").write_text(manifest)
    src = root / "src"
    src.mkdir()
    helper = "permutation.mkt" if kind == "permutation" else "bytes.mkt"
    shutil.copy(HERE / helper, src / "output.mkt")
    source = ["mod output;"]
    if kind in ("sha512", "sha3"):
        source.append(f"use {kind}::Algorithm;")
    if kind == "sha3":
        shutil.copy(HERE / "sponge.mkt", src)
        source.append("mod sponge;")
    main = ["fn main() -> u8 uses io {"]
    for index, (name, length, values) in enumerate(cases):
        body = case_body(name, length, len(values))
        source.append(f"fn case{index}() -> bool uses io {{\n{body}\n}}")
        main.append(f"if !case{index}() {{ return 1; }}\nprintln();")
    (src / "main.mkt").write_text("\n".join(source + main + ["0", "}"]) + "\n")


def compare(label, lines, expected):
    for line, (name, length, values) in zip(lines, expected, strict=True):
        actual = [int(word) for word in line.split()]
        if actual != values:
            raise ValueError(f"{label} mismatch for {name}, input {length}, output size {len(values)}")
    print(f"{label} matched {len(expected)} Rust records", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=LIBRARIES.parent / "target/debug/kamotsu")
    parser.add_argument("--backend", choices=["both", "native", "interpreter"], default="both")
    args = parser.parse_args()
    compiler = args.kamotsu.resolve()
    records = {}
    for line in run("cargo", "run", "--quiet", "--offline", "--locked", cwd=HERE):
        name, length, *values = line.split()
        records.setdefault(family(name), []).append((name, int(length), list(map(int, values))))
    counts = {kind: len(cases) for kind, cases in records.items()}
    if counts != {"sha2": 10, "sha512": 20, "sha3": 21, "blake2": 12, "permutation": 25}:
        raise ValueError(f"unexpected oracle coverage {counts}")
    for kind, cases in records.items():
        with tempfile.TemporaryDirectory(prefix=f"makoto-{kind}-") as tmp:
            root = Path(tmp)
            write_package(root, kind, cases)
            if args.backend in ("both", "interpreter"):
                compare(f"{kind} interpreter", run(compiler, "run", cwd=root), cases)
            if args.backend in ("both", "native"):
                run(compiler, "build", cwd=root)
                compare(f"{kind} native", run(root / "target/debug/vectors", cwd=root), cases)


if __name__ == "__main__":
    main()
