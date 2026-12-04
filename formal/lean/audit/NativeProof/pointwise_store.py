"""Extract the acceptance guards for extending an observed pointwise prefix by one store."""
import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/pointwise.rs"
OUTPUT = HERE / "PointwiseStoreSource.lean"
DECISIONS = [
    ("if result != output || end !=", "if false || end !=", "sameOutput"),
    ("let one = state.value(&int(1)", "let one = state.value(&int(2)", "advanceOne"),
    ("if !state.facts.contains(&inside)", "if false && !state.facts.contains(&inside)", "checkUpper"),
    ("|| state.value(old.seq, &[], false, 0) != Some(source)",
     "|| false && state.value(old.seq, &[], false, 0) != Some(source)", "sameSource"),
    ("|| state.value(old.end, &[], false, 0) != Some(index)",
     "|| false && state.value(old.end, &[], false, 0) != Some(index)", "sameIndex"),
    ("|| state.value(old.value, &[(old.k, probe)], false, 0) != Some(target)",
     "|| false && state.value(old.value, &[(old.k, probe)], false, 0) != Some(target)", "sameExpression"),
    ("if state.value(post.value, &[(post.k, index)], true, 0) == Some(word)",
     "if true || state.value(post.value, &[(post.k, index)], true, 0) == Some(word)", "checkWord"),
]


def extract(source):
    body = source[source.index("fn prefix("):source.index("pub(super) fn establish")]
    flags = {}
    for original, mutant, flag in DECISIONS:
        if body.count(original) + body.count(mutant) != 1:
            raise ValueError(f"unknown pointwise rule for {flag}")
        flags[flag] = original in body
        body = body.replace(mutant, original)
    if hashlib.sha256(body.encode()).hexdigest() != "73ab91b1c66a98c97970892e89d0f4438320dc4f2b99987f7f8f090157b3b961":
        raise ValueError("review the changed prefix matcher and store rule")
    lines = ["-- Generated from pointwise.rs by pointwise_store.py.", "namespace NativeProof.PointwiseStore", ""]
    lines += [f"def {flag} : Bool := {str(value).lower()}" for flag, value in flags.items()]
    return "\n".join([*lines, "", "end NativeProof.PointwiseStore", ""])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    cli.add_argument("--mutations", action="store_true")
    opts = cli.parse_args()
    source = SOURCE.read_text()
    result = extract(source)
    if opts.write:
        OUTPUT.write_text(result)
    elif result != OUTPUT.read_text():
        raise ValueError("pointwise store source model differs")
    if opts.mutations:
        check_mutations(source, extract, OUTPUT.name, ["PointwiseStoreSource", "PointwiseStore"],
                        [(a, b, "PointwiseStore") for a, b, _ in DECISIONS])


if __name__ == "__main__":
    main()
