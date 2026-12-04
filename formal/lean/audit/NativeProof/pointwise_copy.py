"""Extract the pointwise pure-fragment choices from Ukehi's actual one-step substitution."""
import argparse
import hashlib
from pathlib import Path
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
UKEHI = HERE.parents[3] / "crates/ukehi/src"
OUT = HERE / "PointwiseCopySource.lean"
DECISIONS = [
    ('.ok_or("unbound variable in recursive definition")?', ".unwrap_or(t)", "boundOnly"),
    ("let rhs = self.copy(v, next)?;", "let rhs = self.copy(body, next)?;", "letRhs"),
    ("self.env.insert(b.id, rhs)", "self.env.insert(b.id, v.as_ref().clone())", "insertCopied"),
    ("self.copy(a, next)?, self.copy(b, next)?", "self.copy(b, next)?, self.copy(a, next)?", "binaryOrder"),
    ("self.forbidden.remove(&b.id);\n                Term::Ite(c, a, v)",
     "self.forbidden.remove(&b.id);\n                Term::Ite(c, v, a)", "guardOrder"),
    ("*id).zip(args).collect()", "*id).zip(args.into_iter().rev()).collect()", "formalOrder"),
]


def source():
    eq = (UKEHI/"equations.rs").read_text()
    impl = eq[eq.index("struct Substitute<'a>"):eq.index("pub(crate) fn same_formula")]
    uf = (UKEHI/"unfold.rs").read_text()
    call = uf[uf.index("    pub fn observed_body"):uf.index("    /// Exact one-step equation")]
    return impl + call


def extract(src):
    shape = src
    flags = []
    for old, new, name in DECISIONS:
        if shape.count(old)+shape.count(new)!=1: raise ValueError("unrecognized " + name)
        flags.append(f"def {name} : Bool := {str(old in shape).lower()}")
        shape = shape.replace(new,old)
    if hashlib.sha256(shape.encode()).hexdigest()!=DIGEST:
        raise ValueError("review changed Ukehi substitution traversal")
    return "\n".join(["-- Generated from Ukehi's observed_body and applied_body.",
                      "namespace NativeProof.PointwiseCopySource",*flags,"end NativeProof.PointwiseCopySource",""])


DIGEST = "b117a3723352cb6ddc3ee99953143d5457974a6dc4efa793b8e1d1e5f3891222"
if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write",action="store_true")
    cli.add_argument("--mutations",action="store_true")
    a=cli.parse_args()
    src=source()
    generated=extract(src)
    if a.write: OUT.write_text(generated)
    elif OUT.read_text()!=generated: raise ValueError("stale Ukehi substitution model")
    if a.mutations:
        check_mutations(src,extract,OUT.name,["PointwiseCopySource","PointwiseCopy"],
                        [(o,n,"PointwiseCopy") for o,n,_ in DECISIONS])
