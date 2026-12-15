"""Check the compiled negative-decimal helper against independent signed integers.

From the workspace root run
    python3 -B libraries/studies/host-callers/diagnostics/signed_residue.py EXPORT --kamotsu target/release/kamotsu

EXPORT contains the trial's iroha_primitives directory. The temporary Makoto 0.2
binary uses the unmodified private function and its recursive specification.
This checks the sign, width and scale arithmetic after normal frame validation.
"""

import argparse
from pathlib import Path
from random import Random
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent)]
from libraries.studies.qualification import isolated_env
from writers.check import select

MANIFEST = """[package]
name = "residue_probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
io = true
"""

DRIVER = """
fn main() -> u8
    uses io
{
    let mut remaining: usize = 1000000;
    while remaining > 0
        decreases remaining
    {
        let n = match read_byte() { Some(x) => x as usize, None => { return 0; } };
        let scale = match read_byte() { Some(x) => x, None => { return 1; } };
        let start = match read_byte() { Some(x) => x as usize, None => { return 2; } };
        if n == 0 || n > 64 || start > 64 || scale > 28 { return 3; }
        let mut data = [0xa5u8; 128];
        let mut i: usize = 0;
        while i < n
            decreases n - i
        {
            let b = match read_byte() { Some(x) => x, None => { return 4; } };
            data[start + i] = b;
            i += 1;
        }
        let accepted = negative_decimal(&data, start + n, n, scale);
        print_uint(if accepted { 1 } else { 0 });
        remaining -= 1;
    }
    5
}
"""


def cases():
    """All one- and two-byte negative encodings, then samples at every width."""
    rng = Random(20001214)
    for width in (1, 2):
        for value in range(-(1 << (width * 8 - 1)), 0):
            for scale in (0, 1):
                yield value.to_bytes(width, "little", signed=True), scale
    for width in range(1, 65):
        minimum = -(1 << (width * 8 - 1))
        for value in (-1, -10, -128, minimum, minimum + 1):
            for scale in (0, 1, 28):
                yield value.to_bytes(width, "little", signed=True), scale
        for _ in range(1000):
            data = rng.randbytes(width - 1) + bytes([rng.randint(128, 255)])
            yield data, rng.randint(0, 28)


def previous(data, scale):
    """Model the prior implementation's 64-byte magnitude scratch buffer."""
    if len(data) > 1 and data[-1] == 255 and data[-2] >= 128:
        return False
    if scale == 0:
        return True
    magnitude = bytearray(64)
    carry = 1
    for i, byte in enumerate(data):
        word = (byte ^ 255) + carry
        magnitude[i] = word % 256
        carry = word >> 8
    return int.from_bytes(magnitude, "little") % 10 != 0


def compare(program, env):
    samples = list(cases())
    wire = bytearray()
    for index, (data, scale) in enumerate(samples):
        # Vary both the untouched prefix and the trailing space in the buffer.
        wire.extend((len(data), scale, index % 65))
        wire.extend(data)
    output = subprocess.run([program], input=wire, stdout=subprocess.PIPE, env=env, check=True).stdout
    if len(output) != len(samples):
        raise ValueError(f"Expected {len(samples)} verdicts, got {len(output)}")
    for index, ((data, scale), result) in enumerate(zip(samples, output, strict=True)):
        signed = int.from_bytes(data, "little", signed=True)
        # Minimal negative encodings lie below the next shorter width's lower bound.
        minimal = len(data) == 1 or signed < -(1 << (8 * (len(data) - 1) - 1))
        expected = minimal and (scale == 0 or signed % 10 != 0)
        prior = previous(data, scale)
        if result != ord("0") + expected or prior != expected:
            raise ValueError(f"{data.hex()} at offset {index % 65}, scale {scale}, "
                             f"expected {expected}, prior model {prior}, compiled byte {result}")
    print(f"Matched {len(samples):,} negative-decimal inputs across widths 1 through 64.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--kamotsu", type=Path, default=HERE.parents[3] / "target/release/kamotsu")
    args = parser.parse_args()
    src = args.export / "iroha_primitives/src"
    spec = select(src / "numeric_frame.spec.mkt", "negative_remainder")
    code = select(src / "numeric_frame.mkt", "negative_decimal")
    with tempfile.TemporaryDirectory(prefix="signed-residue-") as tmp:
        work = Path(tmp).resolve()
        tool = work / "kamotsu"
        shutil.copy2(args.kamotsu, tool)
        tool.chmod(0o555)
        (work / "Kamotsu.toml").write_text(MANIFEST)
        (work / "src").mkdir()
        (work / "src/main.mkt").write_text(spec + "\n" + code + DRIVER)
        env = isolated_env(work)
        env.setdefault("KAMOTSU_JOBS", "2")
        subprocess.run([tool, "build"], cwd=work, env=env, check=True)
        compare(work / "target/debug/residue_probe", env)


if __name__ == "__main__":
    main()
