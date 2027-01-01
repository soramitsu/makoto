"""Check the self-hosted Makoto drivers against frozen independent vectors."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
TOOLCHAIN = LIBRARIES.parent / "toolchain"
REFERENCE = "0fecc9374a461da88734055fba33c895d07ab7be0d4ba0fdf8671b0ab10a8c44"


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
    if len(lines) != len(expected):
        raise ValueError(f"{label} emitted {len(lines)} records, expected {len(expected)}")
    for line, (name, length, values) in zip(lines, expected):
        actual = [int(word) for word in line.split()]
        if actual != values:
            raise ValueError(f"{label} mismatch for {name}, input {length}, output size {len(values)}")
    print(f"{label} matched {len(expected)} independent records", flush=True)


def check_seed(seed, work, name, modules, cases):
    # Frame the same four Makoto drivers used by the pinned export suite.
    # Only these sources reach the compiler. The reference stays outside.
    root = work / name
    root.mkdir()
    driver = TOOLCHAIN / "maintainer/hashes" / (name + ".mkt")
    declarations = "".join(f"mod {module};\n" for module in modules)
    (root / "main.mkt").write_text(declarations + driver.read_text())
    for module in modules:
        library = "sha2" if module == "sha512" else module
        for suffix in (".mkt", ".spec.mkt", ".proof.mkt"):
            source = LIBRARIES / library / "src" / (module + suffix)
            if suffix == ".proof.mkt" and not source.exists():
                continue
            shutil.copyfile(source, root / source.name)
    helper = "permutation.mkt" if name == "keccak" else "bytes.mkt"
    shutil.copyfile(HERE / helper, root / "output.mkt")
    inputs = [*modules, "output"]
    if name == "sha3":
        shutil.copyfile(HERE / "sponge.mkt", root / "sponge.mkt")
        inputs.append("sponge")
    source = subprocess.check_output(["sh", TOOLCHAIN / "input.sh", root, *inputs])
    generated = subprocess.check_output([seed], input=source)
    exe = root / "observe"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Werror=return-type",
                    "-x", "c", "-", "-o", exe], input=generated, check=True)
    compare(f"{name} self-hosted", run(exe, cwd=root), cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=LIBRARIES.parent / "target/toolchain/makoto-seed")
    parser.add_argument("--kamotsu", type=Path, help="also compare an existing Kamotsu executable")
    parser.add_argument("--backend", choices=["both", "native", "interpreter"],
                        help="select a legacy Kamotsu comparison")
    args = parser.parse_args()
    reference = (HERE / "reference.txt").read_text(encoding="ascii")
    if hashlib.sha256(reference.encode("ascii")).hexdigest() != REFERENCE:
        raise ValueError("Reference records differ from the pinned independent output")
    records = {}
    for line in reference.splitlines():
        name, length, *values = line.split()
        records.setdefault(family(name), []).append((name, int(length), list(map(int, values))))
    counts = {kind: len(cases) for kind, cases in records.items()}
    if counts != {"sha2": 10, "sha512": 20, "sha3": 21, "blake2": 12, "permutation": 25}:
        raise ValueError(f"unexpected oracle coverage {counts}")
    with tempfile.TemporaryDirectory(prefix="makoto-hashes-") as tmp:
        work = Path(tmp)
        check_seed(args.seed, work, "sha2", ["sha2", "sha512"], records["sha2"] + records["sha512"])
        check_seed(args.seed, work, "sha3", ["sha3", "keccak"], records["sha3"])
        check_seed(args.seed, work, "blake2", ["blake2"], records["blake2"])
        check_seed(args.seed, work, "keccak", ["keccak"], records["permutation"])
    if args.kamotsu is None and args.backend is None:
        return
    compiler = (args.kamotsu or LIBRARIES.parent / "target/makoto/bin/kamotsu").resolve()
    backend = args.backend or "both"
    for kind, cases in records.items():
        with tempfile.TemporaryDirectory(prefix=f"makoto-{kind}-") as tmp:
            root = Path(tmp)
            write_package(root, kind, cases)
            if backend in ("both", "interpreter"):
                compare(f"{kind} interpreter", run(compiler, "run", cwd=root), cases)
            if backend in ("both", "native"):
                run(compiler, "build", cwd=root)
                compare(f"{kind} native", run(root / "target/debug/vectors", cwd=root), cases)


if __name__ == "__main__":
    main()
