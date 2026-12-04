"""Bind the declaration printer, table storage and observed-call parameter ordering to Lean."""
import argparse
from pathlib import Path
import re

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
UKEHI = HERE.parents[3] / "crates/ukehi/src"
NATIVE = HERE.parents[3] / "crates/kamotsu/src/native_proof"


def source():
    defs = (UKEHI/"defs.rs").read_text()
    emit = defs[defs.index("fn spec_fn_block("):]
    store = (UKEHI/"ground.rs").read_text()
    store = store[store.index("    pub(crate) fn insert("):store.index("    pub(crate) fn integer_image(")]
    unfold = (UKEHI/"unfold.rs").read_text()
    instantiated = (UKEHI/"equations.rs").read_text()
    return "\n".join([emit, store, unfold[unfold.index("pub fn from_program("):unfold.index("pub fn recursive_refusal")],
        unfold[unfold.index("pub fn observed_body("):unfold.index("pub fn integer_equation(")],
        instantiated[instantiated.index("pub(crate) fn applied_body("):instantiated.index("pub(crate) fn same_formula(")],
        (NATIVE/"radix_equations.rs").read_text().split("fn form(",1)[1].split("fn classify(",1)[0]])


def extract(s):
    src = re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", s))
    for fixed in ["letdef=definition(p,sf)?;letDefinition{params,result:ret_c,body,..}=&def;",
                  "pr.term(body).map_err", "letdef=definition(p,f)?;table.induction.insert(p,f)?;",
                  "table.ground.insert(&f.name.module,&f.name.name,&def);", "term:def.body.clone()",
                  "crate::equations::applied_body(self.declaration_body(module,name)?,args.clone(),outer)",
                  "letbody=defs.observed_body(&app(head.clone(),xs.clone()),&outer)?;",
                  "classify(head,params,result,&xs,&body)", ".copy(&body.term,0).ok()"]:
        if src.count(fixed) != 1: raise ValueError(f"unsupported declaration transfer around {fixed}")
    positions = {
        "printerOrder":r"for\(bv,c,_\)inparams(\.iter\(\)\.rev\(\))?\{letname=pr\.open\(bv\);",
        "storedOrder":r"params:def\.params\.iter\(\)(\.rev\(\))?\.map\(\|\(b,c,_\)\|\(b\.id,c\.clone\(\)\)\)\.collect\(\)",
        "formalOrder":r"env:body\.params\.iter\(\)(\.rev\(\))?\.map\(\|\(id,_\)\|\*id\)\.zip\(args",
        "appliedOrder":r"\.zip\(args(\.into_iter\(\)\.rev\(\))?\)\.collect\(\),fuel:",
        "classifierOrder":r"letxs:Vec<_>=vars\.iter\(\)(\.rev\(\))?\.map\(\|x\|x\.var\(\)\)\.collect\(\)",
    }
    lines = ["/- Generated from the Ukehi declaration binder pipeline. -/",
             "namespace NativeProof.RadixBinders",""]
    for name,pattern in positions.items():
        hits = re.findall(pattern,src)
        if len(hits)!=1: raise ValueError(f"expected one supported {name}")
        lines.append(f"def {name} (xs : List α) := xs" + (".reverse" if hits[0] else ""))
    return "\n".join([*lines,"","end NativeProof.RadixBinders",""])


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write",action="store_true")
    args.add_argument("--mutations",action="store_true")
    opts=args.parse_args()
    txt=source()
    file=HERE/"RadixBinderSource.lean"
    generated=extract(txt)
    if opts.write: file.write_text(generated)
    elif file.read_text()!=generated: raise SystemExit("stale radix binder source")
    if opts.mutations:
        check_mutations(txt,extract,file.name,["RadixBinderSource","RadixBinding"],[
            ("for (bv, c, _) in params {", "for (bv, c, _) in params.iter().rev() {", "RadixBinding"),
            (".zip(args).collect()", ".zip(args.into_iter().rev()).collect()", "RadixBinding"),
        ])


if __name__ == "__main__":
    main()
