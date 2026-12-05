"""Extract the key layout and three scoped lookup choices of the pointwise checker."""
import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[3] / "crates/kamotsu/src/native_proof/pointwise.rs"
OUT = HERE / "PointwiseIdSource.lean"
DECISIONS = [
    ("Some(*self.nodes.entry(n).or_insert(next))", "Some(*self.nodes.entry(n).or_insert(0))", "freshAtEnd"),
    ("self.intern(Node::Op(*op, l, r))", "self.intern(Node::Op(*op, r, l))", "binaryOrder"),
    ("self.intern(Node::App(head, args))", "self.intern(Node::App(head, args.into_iter().rev().collect()))", "argOrder"),
    (".rev()\n                .find(|(v, _)| v == i)", ".skip(0)\n                .find(|(v, _)| v == i)", "nearest"),
    ("self.vars.insert(*v, id)", "self.vars.insert(*v, 0)", "aliasRhs"),
    ("vars.iter().map(|p| p.id).zip(args)", "vars.iter().map(|p| p.id).zip(args.into_iter().rev())", "formalOrder"),
]


def extract(source):
    pre = source[source.index("#[derive(Hash"):source.index("fn args<'t>")]
    init = source[source.index("    let mut state = Values {"):source.index("    let target = state.value")]
    flags = []
    for old, new, name in DECISIONS:
        if pre.count(old) + pre.count(new) != 1:
            raise ValueError("unrecognized pointwise value operation " + name)
        flags.append(f"def {name} : Bool := {str(old in pre).lower()}")
        pre = pre.replace(new, old)
    if hashlib.sha256((pre+init).encode()).hexdigest() != EXPECTED:
        raise ValueError("review changed pointwise interner, value traversal or premise capture")
    return "\n".join(["-- Generated from pointwise.rs by pointwise_ids.py.",
                      "namespace NativeProof.PointwiseIdSource", *flags,
                      "end NativeProof.PointwiseIdSource", ""])


EXPECTED = "1259b6fef4fefd0e06acddf2308815def9de9f4353783b530f2f50ac666f06e6"
if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    cli.add_argument("--mutations", action="store_true")
    opts = cli.parse_args()
    src = SRC.read_text()
    generated = extract(src)
    if opts.write:
        OUT.write_text(generated)
    elif generated != OUT.read_text():
        raise ValueError("stale pointwise value model")
    if opts.mutations:
        check_mutations(src, extract, OUT.name, ["PointwiseIdSource", "PointwiseIds"],
                        [(a,b,"PointwiseIds") for a,b,_ in DECISIONS])
