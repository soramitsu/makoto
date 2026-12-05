"""Lift the argument guards on congruence facts generated for opaque applications."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/records.rs"
OUTPUT = HERE / "RecordCallSource.lean"
DIGEST = "67d323448b3367fddab42a8f9571efdf7cc441d0f0462fa39e8b3d106e09e2ab"
HEAD_ARITY = "head != other || args.len() != xs.len()"
FILTER = "filter(|(a, b)| a != b)"
STOP = "differences.clear();\n                    break;"
CHANGES = [
    (HEAD_ARITY, "args.len() != xs.len()", "checkHead"),
    (HEAD_ARITY, "head != other", "checkLength"),
    (FILTER, "filter(|(a, b)| a == b)", "differing"),
    (STOP, "break;", "discardPartial"),
]


def extract(source):
    start = source.index("    fn application(")
    body = source[start:source.index("    // For a fixed option", start)]
    settings = {}
    for old, changed, name in CHANGES:
        # Alternatives must be complete expressions, since both malformed
        # head/arity tests are otherwise substrings of the intact condition.
        a = f"if {old} {{" if old == HEAD_ARITY else old
        b = f"if {changed} {{" if old == HEAD_ARITY else changed
        if old == STOP:
            a = "{\n                    " + a + "\n                }"
            b = "{\n                    " + b + "\n                }"
        settings[name] = b not in body
        if not settings[name]:
            body = body.replace(b, a, 1)
    if hashlib.sha256(body.encode()).hexdigest() != DIGEST:
        raise ValueError("unrecognized application comparison, result binding or congruence construction")
    lines = ["-- Generated from records.rs by record_calls.py.", "namespace NativeProof.RecordCall", ""]
    lines.extend(f"def {name} : Bool := {str(value).lower()}" for name, value in settings.items())
    return "\n".join([*lines, "", "end NativeProof.RecordCall", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = SOURCE.read_text().split("#[cfg(test)]", 1)[0]
    model = extract(source)
    if args.write:
        OUTPUT.write_text(model)
    elif model != OUTPUT.read_text():
        raise ValueError("call congruence source differs; regenerate and review")
    if args.mutations:
        check_mutations(source, extract, OUTPUT.name, ["RecordCallSource", "RecordCall"],
                        [(a, b, "RecordCall") for a, b, _ in CHANGES])


if __name__ == "__main__":
    main()
