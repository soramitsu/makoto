"""Check the native whole-word residual fitter on the unsigned count grids."""

import argparse
import subprocess
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory


RESIDUAL = Path(__file__).resolve().parents[2] / "crates/makoto-learn/native/residual"
MANIFEST = """[package]
name = "sensorfit"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
"""

DRIVER = """
const FIELDS: usize = 6;
const TRAIN_ROWS: usize = 4096;
const SIGNALS: usize = 12;
const TERMS: usize = 256;
const TESTS: usize = 3072;
const SUPPORT: usize = 1;

// Lexicographic input order. On the even-count split, the high bit of
// the last reading is determined by the first five.
fn training_row(i: usize, layout: u8) -> [u64; FIELDS] {
    let mut n = i;
    let mut x = [0u64; FIELDS];
    if layout == 1 { n = i / 2; } else { n = i / 4; }
    let mut high = 0u64;
    for k in 0usize..5 {
        let v = (n % 4) as u64;
        x[4 - k] = v;
        high = high +% (v / 2);
        n = n / 4;
    }
    if layout == 1 {
        x[5] = (high % 2) *% 2 +% ((i % 2) as u64);
    } else { x[5] = (i % 4) as u64; }
    x
}

fn count_high(x: &[u64; FIELDS]) -> u32 {
    let mut n = 0u32;
    for j in 0usize..FIELDS {
        if x[j] >= 2 { n = n +% 1; }
    }
    n
}

fn measure(n: usize, layout: u8) -> u8
    uses io
{
    let mut labels = [0u32; TRAIN_ROWS];
    for i in 0usize..TRAIN_ROWS {
        if i < n {
            let x = training_row(i, layout);
            if layout == 2 { labels[i] = if x[0] >= 2 { 1u32 } else { 0u32 }; }
            else { labels[i] = count_high(&x); }
        }
    }
    let mut model = empty_model();
    let report = fit_report(&mut model, &labels, n, layout);
    print_uint(n as u64);
    print_str(" ");
    print_uint(report.status as u64);
    print_str(" ");
    print_uint(model.count as u64);
    print_str(" ");
    print_uint(report.remaining as u64);
    println();
    if model.ready {
        for i in 0usize..TRAIN_ROWS {
            let x = training_row(i, 0);
            match predict(&model, &x) {
                Some(y) => { print_uint(y as u64); println(); },
                None => { return 1; },
            }
        }
    }
    0
}

fn main() -> u8
    uses io
{
    if measure(4096, 2) != 0 { return 1; }
    if measure(4096, 0) != 0 { return 1; }
    measure(2048, 1)
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--makotoc", default="makotoc")
    args = parser.parse_args()
    with TemporaryDirectory() as scratch:
        root = Path(scratch)
        (root / "src").mkdir()
        (root / "Kamotsu.toml").write_text(MANIFEST)
        source = [DRIVER] + [(RESIDUAL / name).read_text() for name in ("predict.mkt", "fit.mkt")]
        (root / "src/main.mkt").write_text("\n".join(source))
        code = subprocess.check_output([args.makotoc, "emit-c", "--release", root])
        exe = root / "fit"
        subprocess.run(["clang", "-std=c11", "-O3", "-x", "c", "-", "-o", exe], input=code, check=True)
        lines = iter(subprocess.check_output([exe], text=True).splitlines())

    print("case,train_n,status,terms,train_wrong,held_out_wrong")
    for case, size in [("control", 4096), ("count-full", 4096), ("count", 2048)]:
        n, status, terms, remaining = map(int, next(lines).split())
        if n != size or status not in (0, 1) or (case == "control" and status != 0):
            raise ValueError(f"unexpected residual result for {case}: {n}, {status}")
        unseen = ""
        if status == 0:
            errors = [0, 0]
            for row in product(range(4), repeat=6):
                expected = sum(x >= 2 for x in row) if case != "control" else int(row[0] >= 2)
                held = case == "count" and expected % 2
                errors[held] += int(next(lines)) != expected
            if remaining or errors[0]:
                raise ValueError("successful fit disagrees with a training label")
            if case == "count":
                unseen = errors[1]
        print(f"{case},{n},{status},{terms},{remaining},{unseen}")


if __name__ == "__main__":
    main()
