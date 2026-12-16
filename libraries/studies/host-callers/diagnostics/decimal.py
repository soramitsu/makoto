"""Compare the compiled Quantity parser with Python integer arithmetic.

From the workspace root run
    python3 -B libraries/studies/host-callers/diagnostics/decimal.py EXPORT --kamotsu target/release/kamotsu

EXPORT contains the pinned iroha_primitives and num_bigint source trees.
The temporary binary uses the parser, its helpers and their proofs unchanged.
"""

import argparse
from io import BytesIO
from itertools import product
from pathlib import Path
from random import Random
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent)]
from libraries.studies.qualification import isolated_env
from writers.check import select

MANIFEST = """[package]
name = "decimal_probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[dependencies]
digits = { path = "../digits" }
[capabilities]
io = true
"""

# Read a start and end offset followed by a fixed-size backing array.
# A successful record contains its scale followed by all 64 little-endian bytes.
DRIVER = """
fn main() -> u8 uses io {
    let mut remaining: usize = 1000000;
    while remaining > 0
        decreases remaining
    {
        let start = match read_byte() { Some(x) => x as usize, None => { return 0; } };
        let end = match read_byte() { Some(x) => x as usize, None => { return 1; } };
        let mut data = [0u8; 192];
        let mut i: usize = 0;
        while i < data.len()
            decreases data.len() - i
        {
            let b = match read_byte() { Some(x) => x, None => { return 2; } };
            data[i] = b;
            i += 1;
        }
        let answer = quantity::parse_decimal(&data, start, end);
        match answer {
            Some(q) => {
                if q.scale > 28 { return 3; }
                let scale = [q.scale as u8];
                print_bytes(&scale);
                print_bytes(&q.magnitude);
            }
            None => {
                let rejected = [255u8];
                print_bytes(&rejected);
            }
        }
        remaining -= 1;
    }
    4
}
"""


def spelling(value, scale):
    digits = str(value).zfill(scale + 1)
    return (digits[:-scale] + "." + digits[-scale:] if scale else digits).encode("ascii")


def model(data, start, end):
    """Normalize with unbounded integers, then require an exact text round trip."""
    if not 0 <= start < end <= len(data):
        return None
    text = data[start:end]
    whole, dot, fraction = text.partition(b".")
    if not whole.isdigit() or (dot and not fraction.isdigit()):
        return None
    value, scale = int(whole + fraction), len(fraction)
    while scale and value % 10 == 0:
        value //= 10
        scale -= 1
    if value >= 1 << 511 or scale > 28 or spelling(value, scale) != text:
        return None
    return value, scale


def texts():
    for length in range(4):
        for chars in product(b"0123456789.+- e", repeat=length):
            yield bytes(chars)
    # Try every byte inside the integral part, at the point and in the fraction.
    for index in range(5):
        for byte in range(256):
            yield b"12.34"[:index] + bytes([byte]) + b"12.34"[index + 1:]
    for width in (153, 154, 155, 156, 192):
        yield b"1" * width
    # Include the 154-digit maximum in its 155-byte fractional spellings.
    # A 512-bit wrap could otherwise make an overflowing input look small.
    for value in (0, 1, 10, 255, 256, (1 << 511) - 1, 1 << 511, 1 << 512, (1 << 512) + 1):
        for scale in range(30):
            yield spelling(value, scale)
    rng = Random(511)
    for bits in range(1, 512):
        value = (1 << (bits - 1)) | rng.getrandbits(bits - 1)
        yield spelling(value, 0)
        text = spelling(value, rng.randint(1, 28))
        yield text
        yield text + b"0"


def cases():
    for i, text in enumerate(texts()):
        room = 192 - len(text)
        start = (0, room // 2, room)[i % 3]
        # Digits outside the selected range would change the result if consumed.
        data = b"7" * start + text + b"8" * (room - start)
        yield data, start, start + len(text)
    for start, end in ((192, 192), (2, 1), (190, 193), (191, 255), (254, 255)):
        yield b"1" * 192, start, end


def compare(program, env):
    samples = list(cases())
    wire = b"".join(bytes((start, end)) + data for data, start, end in samples)
    output = BytesIO(subprocess.run([program], input=wire, stdout=subprocess.PIPE,
                                    env=env, check=True).stdout)
    accepted = 0
    for data, start, end in samples:
        answer = model(data, start, end)
        if answer is None:
            expected = b"\xff"
        else:
            value, scale = answer
            expected = bytes([scale]) + value.to_bytes(64, "little")
            accepted += 1
        actual = output.read(len(expected))
        if actual != expected:
            raise ValueError(f"Span [{start}, {end}) {data[start:end]!r}: expected {answer}, "
                             f"got record {actual.hex()}")
    if output.read(1):
        raise ValueError("Unexpected extra output after the last decimal")
    print(f"Matched {len(samples):,} decimal spans with {accepted:,} exact values "
          f"and {len(samples) - accepted:,} rejections.")


def prepare(export, work):
    deps = work / "digits"
    (deps / "src").mkdir(parents=True)
    (deps / "Kamotsu.toml").write_text("""[package]
name = "digits"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["biguint", "quantity"]
""")
    sources = {
        "biguint": ("num_bigint", "checked_mul_add_small residue rem_small",
                    "digit mul_carry mul_byte checked_mul_add_small residual remainder rem_small",
                    "mul_prefix rem_step"),
        "quantity": ("iroha_primitives", "zero valid parse_decimal parse_digits failed_decimal scan_next",
                     "Quantity canonical zero valid DecimalProduct append_digit Decimal initial_decimal "
                     "rejected_decimal scan_step decimal_scan parse_decimal EMPTY_AMOUNT",
                     "append_extend append_prefix appended"),
    }
    for module, (owner, code, spec, proof) in sources.items():
        for suffix, names in ((".mkt", code), (".spec.mkt", spec), (".proof.mkt", proof)):
            name = module + suffix
            source = export / owner / "src" / name
            part = select(source, names)
            if suffix == ".spec.mkt":
                for example in re.findall(r"(?ms)^example .*?;[ \t]*$", source.read_text()):
                    if example.split("(", 1)[0].split()[1] in code.split():
                        part += "\n" + example + "\n"
            (deps / "src" / name).write_text(part)
    package = work / "decimal_probe"
    (package / "src").mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(MANIFEST)
    (package / "src/main.mkt").write_text(DRIVER)
    return package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--kamotsu", type=Path, default=HERE.parents[3] / "target/release/kamotsu")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="quantity-decimal-") as tmp:
        work = Path(tmp).resolve()
        tool = work / "kamotsu"
        shutil.copy2(args.kamotsu, tool)
        tool.chmod(0o555)
        env = isolated_env(work)
        env.setdefault("KAMOTSU_JOBS", "2")
        package = prepare(args.export, work)
        subprocess.run([tool, "build"], cwd=package, env=env, check=True)
        compare(package / "target/debug/decimal_probe", env)


if __name__ == "__main__":
    main()
