"""Extract sequence length lowering from the production Ukehi term visitor."""
import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
OUTPUT = HERE / "DirectSequenceSource.lean"
# Keep model choices at the concrete Rust statements where their behavior changes.
RULES = (
    ("Ok(Value::Int(self.term(s, child)?.sequence()?.1))",
     "Ok(Value::Int(self.constant(0)))", "readLength"),
    ("let (element, length) = self.term(s, child)?.sequence()?;",
     "let (element, _) = self.term(s, child)?.sequence()?; let length = self.constant(0);", "keepUpdate"),
    ("length[0].checked_add(1)", "length[0].checked_add(2)", "pushOne"),
    ("let length = combine(a, &b, i128::checked_add)?;",
     "let length = combine(a, &b, i128::checked_sub)?;", "concatAdd"),
    ("if element != other {", "if false {", "checkConcatCarrier"),
    ("length: self.constant(values.len() as i128)", "length: self.constant(0)", "literalSize"),
    ("return self.int_binary(Op::Eq, x.clone(), y.clone())?.prop();",
     "return self.int_binary(Op::Ne, x.clone(), y.clone())?.prop();", "equalLengths"),
    ("if a != b {", "if false /* premise */ {", "checkPremiseCarrier"),
    ('unsupported("unsupported sequence content equality")',
     'Ok(Value::Prop(self.insert(Formula::Constant(true))))', "wholePositiveOnly"),
)

def fragments(text):
    def part(start, end):
        i = text.index(start)
        return text[i:text.index(end, i)]
    return "\n".join([
        part("    fn sequence(self)", "\n}\n"),
        part("    fn constant(&self", "    fn nonnegative("),
        part("    fn hypothesis(", "    fn term("),
        part('            Term::App(f, args)\n                if matches!(\n                    f.as_ref(),\n                    Term::Const(\n                        "Makoto.Seq.len"', "            Term::Let("),
        part("            Term::ListLit(element, values)", "            Term::NoneLit"),
        part("    fn binary(", "            (Value::Int(a), Value::Int(b))"),
        part("fn combine(", "\n// If the variable"),
    ])

def extract(source):
    shape = source
    fields = []
    for old, changed, name in RULES:
        if shape.count(old) + shape.count(changed) != 1:
            raise ValueError(f"unrecognized sequence operation {name}")
        fields.append(f"def {name} : Bool := {str(old in shape).lower()}")
        shape = shape.replace(changed, old)
    if hashlib.sha256(shape.encode()).hexdigest() != DIGEST:
        raise ValueError("review the changed sequence term, premise or checked row operations")
    return "\n".join(["-- Generated from Lowering::term, hypothesis and the finite vector operations.",
                      "namespace NativeProof.DirectSequenceSource", *fields,
                      "end NativeProof.DirectSequenceSource", ""])

DIGEST = "26c4e1992a5cbe532d922c1cb0b6f3118bed5f0d3a9a96557b135f55a4a1d4b5"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source = fragments(LOWER.read_text())
    lean = extract(source)
    if args.write:
        OUTPUT.write_text(lean)
    elif OUTPUT.read_text() != lean:
        raise ValueError("stale sequence lowering audit")
    if args.mutations:
        check_mutations(source, extract, OUTPUT.name, ["DirectSequenceSource", "DirectSequence"],
                        [(a,b,"DirectSequence") for a,b,_ in RULES])

if __name__ == "__main__":
    main()
