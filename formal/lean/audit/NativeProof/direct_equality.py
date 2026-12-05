"""Bind checked row equality and its graph insertions to Lowering::int_binary."""
import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
OUTPUT = HERE / "DirectEqualitySource.lean"
RULES = (
    ("combine(a, &b, i128::checked_sub)", "combine(a, &b, i128::checked_add)", "subtractRight"),
    ("scale(diff.clone(), -1)", "scale(diff.clone(), 1)", "reverseSign"),
    ("self.insert(Formula::And(ge, le))", "self.insert(Formula::Or(ge, le))", "bothSigns"),
)

def fragment(text):
    start = text.index("            Op::Eq | Op::Ne => {", text.index("    fn int_binary("))
    end = text.index("            Op::Mul => unsupported", start)
    helpers = text[text.index("fn scale(mut a:"):text.index("// If the variable part is a multiple")]
    return text[start:end] + helpers

def extract(text):
    normalized = text
    fields = []
    for old, changed, name in RULES:
        if normalized.count(old) + normalized.count(changed) != 1:
            raise ValueError(f"unrecognized native equality operation {name}")
        fields.append(f"def {name} : Bool := {str(old in normalized).lower()}")
        normalized = normalized.replace(changed, old)
    if hashlib.sha256(normalized.encode()).hexdigest() != DIGEST:
        raise ValueError("review the integer equality arm and its checked row operations")
    return "\n".join(["-- Generated from Lowering::int_binary's integer equality arm.",
                      "namespace NativeProof.DirectEqualitySource", *fields,
                      "end NativeProof.DirectEqualitySource", ""])

DIGEST = "96cedbf52f69b96c7f3f81b412a45f1d530c4d066dd44681bc187d26ae6a82a1"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = fragment(LOWER.read_text())
    model = extract(source)
    if args.write:
        OUTPUT.write_text(model)
    elif OUTPUT.read_text() != model:
        raise ValueError("stale checked equality model")
    if args.mutations:
        check_mutations(source, extract, OUTPUT.name, ["DirectEqualitySource", "DirectEquality"],
                        [(a,b,"DirectEquality") for a,b,_ in RULES])

if __name__ == "__main__":
    main()
