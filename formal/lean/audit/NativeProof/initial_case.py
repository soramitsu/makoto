"""Recover the scheduler's initial assignments and parent links from lower.rs."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
OUTPUT = HERE / "InitialCaseSource.lean"
RULES = [
    ("initial.assign(id, value);", "initial.assign(id, !value);", "constantPolarity"),
    ("Formula::Not(a) => parents[a].push(id)", "Formula::Not(a) => parents[id].push(id)", "unaryChild"),
    ("\n                    parents[b].push(id);", "\n                    parents[a].push(id);", "secondChild"),
    ("if a != b {\n                    parents", "if a == b {\n                    parents", "distinctChild"),
    ("known: vec![None; formulas.len()]", "known: vec![Some(false); formulas.len()]", "startsUnknown"),
    ("if !initial.assign(id, value) {", "if initial.assign(id, value) {", "rejectConflict"),
]


def extract(source):
    start = source.index("    let mut parents = vec![")
    body = source[start:source.index("    let mut cases = vec![initial];", start)]
    lines = ["-- Generated from expand_with_cuts.", "namespace NativeProof.InitialCase", ""]
    for original, changed, name in RULES:
        if body.count(original) + body.count(changed) != 1:
            raise ValueError(f"unrecognized initial case operation: {name}")
        value = original in body
        lines.append(f"def {name} : Bool := {str(value).lower()}")
        body = body.replace(changed, original)
    if hashlib.sha256(body.encode()).hexdigest() != "74d6f34b26cb9aa5608383300901d018d1fcb424ac351723f6b618944ea86350":
        raise ValueError("review changed initial case construction")
    return "\n".join([*lines, "", "end NativeProof.InitialCase", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text()
    data = extract(source)
    if args.write:
        OUTPUT.write_text(data)
    elif OUTPUT.read_text() != data:
        raise ValueError("stale initial case extraction")
    if args.mutations:
        check_mutations(
            source, extract, OUTPUT.name, ["InitialCaseSource", "InitialCase"],
            [(original, changed, "InitialCase") for original, changed, _ in RULES],
        )


if __name__ == "__main__":
    main()
