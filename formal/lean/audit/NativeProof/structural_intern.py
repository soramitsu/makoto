"""Bind the executable interner to the production formula key and Lowering::insert."""
import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
OUT = HERE / "StructuralInternSource.lean"
DECISIONS = (
    ("return *id;", "return 0;", "useHit"),
    ("let id = self.formulas.len();", "let id = self.formulas.len() + 1;", "nextIndex"),
    ("self.formulas.push(formula.clone());", "self.formulas.push(Formula::Constant(false));", "appendKey"),
    ("self.interned.insert(formula, id);", "self.interned.insert(formula, 0);", "storeIndex"),
)


def source():
    src = LOWER.read_text()
    keys = src[src.index("#[derive(Clone, PartialEq, Eq, Hash)]"):src.index("#[derive(Clone, Copy)]",src.index("pub(super) enum Formula {"))]
    methods = src[src.index("    fn insert(&mut self, formula"):src.index("    fn constant(")]
    layout = [s for s in ("type Row = Vec<i128>;", "type Id = usize;", "    formulas: Vec<Formula>,",
                          "    interned: HashMap<Formula, Id>,", "        formulas: Vec::new(),",
                          "        interned: HashMap::new(),") if s in src]
    if len(layout) != 6:
        raise ValueError("unexpected interning key, cache type or initial state")
    return "\n".join(layout) + "\n" + keys + methods


def extract(text):
    shape = text
    defs = []
    for old, new, field in DECISIONS:
        if shape.count(old) + shape.count(new) != 1:
            raise ValueError("unrecognized interning operation " + field)
        defs.append(f"def {field} : Bool := {str(old in shape).lower()}")
        shape = shape.replace(new,old)
    if hashlib.sha256(shape.encode()).hexdigest() != DIGEST:
        raise ValueError("review the changed structural key, simplifier or cache operations")
    return "\n".join(["-- Generated from the actual Formula and Lowering::insert definitions.",
                      "namespace NativeProof.StructuralInternSource", *defs,
                      "end NativeProof.StructuralInternSource", ""])


DIGEST = "3295717bc7f077e4782170476fdc00b9bb24236cbc7e11b734e176c7c57052be"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--mutations",action="store_true")
    args=parser.parse_args()
    original=source()
    out=extract(original)
    if args.write:
        OUT.write_text(out)
    elif OUT.read_text()!=out:
        raise ValueError("outdated interner source model")
    if args.mutations:
        check_mutations(original,extract,OUT.name,["StructuralInternSource","StructuralCache","StructuralControls"],
                        [(old,new,"StructuralControls") for old,new,_ in DECISIONS])
