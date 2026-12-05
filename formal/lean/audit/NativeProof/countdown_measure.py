"""Read the source countdown measure selector and its emitted rank comparison."""
import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/ukehi/src/countdown.rs"
OUTPUT = HERE / "CountdownMeasureSource.lean"
RULES = [
    ("let [m] = f.decreases.as_slice() else", "let [m, ..] = f.decreases.as_slice() else", "singleton"),
    ("if m.ty != Ty::MathInt", "if m.ty == Ty::MathInt", "integerMeasure"),
    ("(high != low).then_some(Measure::Interval", "(high == low).then_some(Measure::Interval", "distinctEnds"),
    ("position(|p| *p == id)", "position(|p| *p != id)", "sameFormal"),
    ("let (high, low) = (param(a, false)?, param(b, false)?)",
     "let (high, low) = (param(b, false)?, param(a, false)?)", "sourceOrder"),
    ("def.params[high].1 == Carrier::Int && def.params[low].1 == Carrier::Int",
     "def.params[high].1 == Carrier::Int || def.params[low].1 == Carrier::Int", "bothIntegers"),
    ("infix(Op::Sub, params[high].var(), params[low].var())",
     "infix(Op::Sub, params[low].var(), params[high].var())", "emittedOrder"),
    ("infix(Op::Add, m, int(1))", "infix(Op::Add, m, int(0))", "addOne"),
    ("termination_components(p, f, &def)? != [expected]",
     "termination_components(p, f, &def)?.is_empty()", "exactRank"),
]


def extract(source):
    start = source.index("fn measure(")
    carriers = source.index("    let carriers_match = match measure")
    fragments = [
        source[start:source.index("\nfn assess", start)],
        source[carriers:source.index("    let mut logic", carriers)],
    ]
    flags = {}
    for original, changed, key in RULES:
        if sum(part.count(original) + part.count(changed) for part in fragments) != 1:
            raise ValueError(f"unknown rank code for {key}")
        flags[key] = any(original in part for part in fragments)
        fragments = [part.replace(changed, original) for part in fragments]
    expected = [
        "9e44fc08ca53e3aba8685e352b5dac035330814ad71f6954c931111c4df2d2bb",
        "bc7201bdab731f7f7e9d0437c4b9c204ce9d47c9416e6a597f538a3ddff33807",
    ]
    if [hashlib.sha256(part.encode()).hexdigest() for part in fragments] != expected:
        raise ValueError("review changed countdown measure selection")
    lines = [
        "-- Generated from the two countdown measure checks.",
        "namespace NativeProof.CountdownMeasure",
        "",
        *(f"def {key} : Bool := {str(flag).lower()}" for key, flag in flags.items()),
        "",
        "end NativeProof.CountdownMeasure",
        "",
    ]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    result = extract(source)
    if args.write:
        OUTPUT.write_text(result)
    elif OUTPUT.read_text() != result:
        raise ValueError("countdown source and audited rank differ")
    if args.mutations:
        check_mutations(
            source, extract, OUTPUT.name, ["CountdownMeasureSource", "CountdownMeasure"],
            [(original, changed, "CountdownMeasure") for original, changed, _ in RULES],
        )


if __name__ == "__main__":
    main()
