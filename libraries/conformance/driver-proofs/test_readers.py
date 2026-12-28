"""Compare the five IVM drivers' little-endian readers with Python's struct module."""
import argparse
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import tempfile

DRIVERS = ("", "crypto", "host", "literals", "memory")


def make_probe(libraries, folder):
    source = libraries / "ivm/conformance"
    manifest = (source / "Kamotsu.toml").read_text()
    manifest = re.sub(r'(?m)^name\s*=.*$', 'name = "reader_probe"', manifest)
    manifest = re.sub(r'(?ms)^\[dependencies\].*?(?=^\[|\Z)', '', manifest)
    (folder / "Kamotsu.toml").write_text(manifest)
    (folder / "src").mkdir()
    helpers = []
    reads = []
    for i, child in enumerate(DRIVERS):
        text = (source / child / "src/main.mkt").read_text()
        start = text.index("fn finish_number(")
        second = text.index("\nfn ", start)
        end = text.index("\nfn ", second + 1)
        code = text[start:end]
        reader = "read_number" if "fn read_number(" in code else "number"
        # Only rename functions to avoid collisions between the five modules.
        code = re.sub(r"\bfinish_number\(", f"finish_{i}(", code)
        code = re.sub(rf"\b{reader}\(", f"next_{i}(", code)
        helpers.append(code)
        if i:
            reads.append(f"let first_{i} = match read_byte() {{ Some(v) => v, None => {{ return 1; }} }};")
        for j, call in enumerate((f"finish_{i}(first_{i})", f"next_{i}()")):
            reads.append(f"let v_{i}_{j} = match {call} {{ Some(v) => v, None => {{ return 1; }} }};")
    writes = [f"print_uint(v_{i}_{j}); println();" for i in range(len(DRIVERS)) for j in range(2)]
    body = "\n        ".join(reads + writes)
    main = """
fn main() -> u8
    uses io
{
    let mut remaining: usize = 100000;
    while remaining > 0
        decreases remaining
    {
        let first_0 = match read_byte() { Some(v) => v, None => { return 0; } };
        BODY
        remaining -= 1;
    }
    2
}
"""
    (folder / "src/main.mkt").write_text("\n".join(helpers) + main.replace("BODY", body))


def run(executable):
    maximum = (1 << 64) - 1
    rng = random.Random(123)
    values = [0, 1, 255, 256, 1 << 32, (1 << 63) - 1, 1 << 63, maximum]
    values += [rng.getrandbits(64) for _ in range(16384)]
    rows = [struct.pack("<10Q", *([n, maximum - n] * len(DRIVERS))) for n in values]
    expected = b"".join(f"{n}\n{maximum - n}\n".encode() * len(DRIVERS) for n in values)
    def check(data, status, stdout):
        result = subprocess.run([executable], input=data, capture_output=True, timeout=180, env={"PATH": ""})
        if result.returncode != status or result.stdout != stdout:
            raise ValueError(f"Unexpected reader result for {len(data)} input bytes, exit {result.returncode}")
    check(b"", 0, b"")
    check(b"".join(rows), 0, expected)
    first = b"0\n18446744073709551615\n" * len(DRIVERS)
    for cut in range(1, len(rows[0])):
        check(rows[0] + rows[-1][:cut], 1, first)
    print(f"{len(rows)} complete records matched. All 79 partial records rejected without partial output.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("libraries", type=Path, help="repaired export from verify.py")
    parser.add_argument("--kamotsu", required=True, type=Path)
    parser.add_argument("--slot", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=args.libraries.resolve().parent) as tmp:
        folder = Path(tmp)
        make_probe(args.libraries.resolve(), folder)
        argv = ([args.slot.resolve()] if args.slot else []) + [
            args.kamotsu.resolve(), "--package", folder, "build"]
        subprocess.run(argv, check=True, env=dict(os.environ, KAMOTSU_JOBS="2", KAMOTSU_EVIDENCE_CACHE="off"))
        run(folder / "target/debug/reader_probe")


if __name__ == "__main__":
    main()
