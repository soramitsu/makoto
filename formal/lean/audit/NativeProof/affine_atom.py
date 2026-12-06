"""Match the production arithmetic-leaf constructor and compare its outputs with Lean."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

from prefix_source import tokens

HERE = Path(__file__).resolve().parent
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
MIN = -(2**127)
MAX = 2**127 - 1


def methods(source):
    constructor = source[source.index("    fn nonnegative("):source.index("    fn variable(")]
    reducer = source[source.index("pub(super) fn reduce_integer_row("):source.index("// Give v and -v")]
    return constructor, reducer


# Bind the complete loops and the call site. Changed arithmetic or an additional
# early return requires review even when it happens outside the observed cases.
SHAPE = '20a301d10ced3c8d132d254b86291bf8ef428422c6f5c7cdb184aab958bc34d2'
MUTATIONS = [
    ("row[0] >= 0", "row[0] > 0"),
    ("let mut divisor = 0u128", "let mut divisor = 1u128"),
    ("row[0].div_euclid(positive)", "row[0] / positive"),
    ("if *coefficient < 0", "if *coefficient <= 0"),
    ("*coefficient /= positive", "*coefficient /= 1"),
]
RUST = """
mod production {
type Row = Vec<i128>;
type Id = Formula;
enum Formula { Constant(bool), Nonnegative(Row) }
struct Lowering;
impl Lowering {
    fn insert(&mut self, formula: Formula) -> Id { formula }
    CONSTRUCTOR
}
REDUCER
pub(super) fn observe() {
    use std::io::{self, BufRead};
    for line in io::stdin().lock().lines() {
        let row = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        match Lowering.nonnegative(row) {
            Formula::Constant(value) => println!(".literal {value}"),
            Formula::Nonnegative(r) => println!(".atom {r:?}"),
        }
    }
}
}
fn main() { production::observe(); }
"""


def observe(directory, constructor, reducer, cases):
    unit = directory / "observe.rs"
    unit.write_text(RUST.replace("CONSTRUCTOR", constructor).replace("REDUCER", reducer))
    program = directory / "observe"
    subprocess.run(["rustc", "--edition=2024", "-Dwarnings", "-O", unit, "-o", program], check=True)
    inputs = "".join(" ".join(map(str, row)) + "\n" for row in cases)
    return subprocess.check_output([program], input=inputs, text=True).splitlines()


def check_cases(constructor, reducer):
    cases = [[c, *a] for c in (MIN, -11, -1, 0, 1, 11, MAX)
             for a in ([], [0, 0], [0, -1], [0, MIN, 0], [MIN, MIN], [2, -4], [10, -6, 14],
                       [0, 12, -18, 7], [MAX, MIN], [MAX, -MAX])]
    with tempfile.TemporaryDirectory(prefix="makoto-affine-atom-") as tmp:
        directory = Path(tmp)
        baseline = observe(directory, constructor, reducer, cases)
        decls = ["import audit.NativeProof.AffineAtom", "open NativeProof.AffineAtom"]
        for row, result in zip(cases, baseline, strict=True):
            decls.append(f"example : request ({row[0]}) {row[1:]} = {result} := by simp only [request, reduce, scan_exact, Nat.gcd_zero_left]; decide")
        unit = directory / "AtomCases.lean"
        unit.write_text("\n".join(decls) + "\n")
        env = os.environ.copy()
        formal = HERE.parents[1]
        env.setdefault("LEAN_PATH", str(formal / ".lake/build/lib/lean"))
        subprocess.run(["lean", "--root", directory, "-DwarningAsError=true", "-o",
                        unit.with_suffix(".olean"), unit], cwd=formal, env=env, check=True)
        env["LEAN_PATH"] = os.pathsep.join([str(directory), env["LEAN_PATH"]])
        subprocess.run(["leanchecker", "AtomCases"], cwd=formal, env=env, check=True)
        for old, new in MUTATIONS:
            if constructor.count(old) + reducer.count(old) != 1:
                raise ValueError(f"ambiguous mutation site {old}")
            changed = observe(directory, constructor.replace(old, new), reducer.replace(old, new), cases)
            if changed == baseline:
                raise ValueError(f"undetected change: {old}")
        print(f"{len(cases)} Rust rows matched independently checked Lean requests; "
              f"{len(MUTATIONS)} changed Rust constructors detected.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cases", action="store_true")
    args = cli.parse_args()
    constructor, reducer = methods(LOWER.read_text())
    if hashlib.sha256(tokens(constructor + reducer).encode()).hexdigest() != SHAPE:
        raise ValueError("review the changed production nonnegative constructor and Euclidean reducer")
    if args.cases:
        check_cases(constructor, reducer)


if __name__ == "__main__":
    main()
