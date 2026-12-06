"""Check the Ukehi specification let renderer against its two Lean interpretations."""

import argparse
from pathlib import Path

from evidence_decoder import block, item, require
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
UKEHI = HERE.parents[3] / "crates/ukehi/src"
THEOREMS = HERE / "ScopedRender.lean"
CHOICES = [
    ("if self.rec {", "if !self.rec {", "keepRecursive"),
    ("self.bound.insert(b.id.0, bv.var())", "self.bound.insert(b.id.0, vt.clone())", "bindFresh"),
    ("Box::new(vt), Box::new(r?)", "Box::new(r?), Box::new(vt)", "rhsFirst"),
    ("self.bound.insert(b.id.0, vt)", "self.bound.insert(b.id.0, Term::Int(0.into()))", "inlineRhs"),
]
ARM = """
SpecKind::Let(b,v,body) => {
    let vt = self.data(v)?;
    if self.rec {
        let bv = Bv::new(names::bound(b.id.0,&b.name,span)?);
        let c = self.carrier(&b.ty,span)?;
        let saved = self.bound.insert(b.id.0,bv.var());
        let r = self.render(body,mode);
        restore(&mut self.bound,b.id.0,saved);
        Term::Let(bv,c,Box::new(vt),Box::new(r?))
    } else {
        let saved = self.bound.insert(b.id.0,vt);
        let r = self.render(body,mode);
        restore(&mut self.bound,b.id.0,saved);
        r?
    }
}
"""


def source():
    src = (UKEHI / "render.rs").read_text()
    term = (UKEHI / "term.rs").read_text()
    require(item(src, "bound_var"), """fn bound_var(&self,b:BoundId,span:Span)->R<Term>{
      self.bound.get(&b.0).or_else(||self.env.bound.get(&b.0)).cloned()
      .ok_or_else(||shape(span,format!("bound variable #{} is not in scope",b.0)))}""")
    require(block(src, "pub(crate) fn restore(m: &mut BTreeMap<u32, Term>, id: u32, saved: Option<Term>) {"),
            """pub(crate) fn restore(m:&mut BTreeMap<u32,Term>,
       id:u32,saved:Option<Term>){match saved{Some(t)=>{m.insert(id,t);}None=>{m.remove(&id);}}}""")
    require(block(term, "pub(crate) fn fresh_bid() -> Bid {"), """pub(crate) fn fresh_bid()->Bid{
       NEXT_BID.fetch_add(1,Ordering::Relaxed)}""")
    require(item(term, "new"), """pub fn new(spelling:impl Into<String>)->Bv{
       Bv{id:fresh_bid(),spelling:Spelling::Fixed(spelling.into())}}""")
    return block(src, "SpecKind::Let(b, v, body) => {")


def lifted(arm):
    original = arm
    rows = []
    for positive, changed, name in CHOICES:
        if arm.count(positive) + arm.count(changed) != 1:
            raise ValueError(f"unrecognized Ukehi render operation {name}")
        rows.append(f"def {name} : Bool := {str(positive in arm).lower()}")
        original = original.replace(changed, positive)
    require(original, ARM)
    program = THEOREMS.read_text()
    begin = program.index("def keepRecursive :")
    end = program.index("-- End of render choices.")
    return program[:begin] + "\n".join(rows) + "\n" + program[end:]


def controls(arm):
    # Compile just the actual traversal and the two exact emitted-term
    # equalities. A changed branch must falsify a term equation by reduction.
    program = lifted(arm)
    return (program[:program.index("def distinct ")]
            + program[program.index("abbrev Renaming "):program.index("private theorem mapped ")]
            + program[program.index("private def nested "):])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    arm = source()
    if lifted(arm) != THEOREMS.read_text():
        raise ValueError("Ukehi render choices differ from the audited Lean model")
    if args.mutations:
        check_mutations(arm, controls, "ScopedRenderControl.lean", ["ScopedRenderControl"],
                        [(before, after, "ScopedRenderControl") for before, after, _ in CHOICES])
    print("Checked ordinary substitution and recursive let emission against the Ukehi renderer.")
