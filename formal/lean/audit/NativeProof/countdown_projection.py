"""Check the original-Core half of countdown admission and its complete input traversal."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path
from assumption_ledger import item
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUTPUT = HERE / "CountdownProjectionSource.lean"
SHAPE = "9177f8fb7e6dc8dc66db70e59d29b066501ea1590a45d5f2b6ce995285ac6b83"
RUST_NODE = "opaque"
# Both source and emitted walks pin assess. The linked-fold recognizer has
# its own tests. Here we check that it is called only after ordinary measure
# selection fails, and only its success can admit a singleton call measure.
LINKED_DISPATCH_MUTATIONS = [
    ("let Some(measure) = measure(f) else", "let Some(measure) = measure(f).filter(|_| false) else"),
    ("[Spec { kind: SpecKind::Call(..), .. }]", "[Spec { kind: SpecKind::Call(..), .. }, ..]"),
    ("[Spec { kind: SpecKind::Call(..), .. }]", "[_]"),
    ("&& linked::admit", "|| linked::admit"),
    ("linked::admit(p, f)?", "true"),
    ("linked::admit(p, f)?", "!linked::admit(p, f)?"),
    ("linked::admit(p, f)?", "linked::admit(p, f).unwrap_or(true)"),
    ("linked::admit(p, f)?", "linked::recognize(p, f, &definition(p, f)?)?.is_some()"),
    ("return Ok(Err(MEASURE));\n    };", "return Ok(Ok(()));\n    };"),
]
CASES = [
    ("rhs", "Term::Let(var, Carrier::Int, Box::new(rhs), Box::new(body))",
     "Term::Let(var, Carrier::Int, Box::new({let _ = rhs; Term::True}), Box::new(body))"),
    ("upper", "children.push(self.term(&r.1, d)?);", "let _ = self.term(&r.1, d)?;"),
    ("arguments", "app(head, self.args(args, d)?)", "app(head, {let _ = self.args(args, d)?; vec![]})"),
    ("quantBody", "children.push(self.term(body, d)?);", "let _ = self.term(body, d)?;"),
]
# Each mutant still projects all the children (including their error and
# scope checks), then discards one before the descent walk can see its calls.
for args, keys in [
    ("s", ["collectionUnary"]),
    ("mk", ["collectionBase", "collectionKey"]),
    ("mkv", ["insertBase", "insertKey", "insertValue"]),
]:
    operands = "vec![" + ", ".join(f"child({x})?" for x in args) + "]"
    for i, key in enumerate(keys):
        CASES.append((key, f"{RUST_NODE}({operands})",
                      f"{RUST_NODE}({{let mut xs = {operands}; xs.remove({i}); xs}})"))
SOURCES = {"ukehi/src/countdown/source.rs": ["Source", RUST_NODE, "term", "args"],
           "ukehi/src/countdown/descent.rs": ["walk","check_requires"],
           "ukehi/src/countdown.rs": ["assess", "from_program", "visit"],
           "makoto-core/src/spec.rs": ["SpecKind", "Binder", "Spec", "SpecBinOp"],
           "ukehi/src/term.rs": ["Term","app","infix","seq_get","seq_len"]}


def sources():
    texts = []
    for path,names in SOURCES.items():
        s = (ROOT / "crates" / path).read_text()
        for n in names:
            texts.append(f"// {path}:{n}\n" + item(s,n))
    return "\n".join(texts)


def translate(src):
    output = ["-- Generated from Ukehi's source projection in countdown/source.rs.",
              "namespace NativeProof.CountdownProjection.Source",""]
    # Independent operand mutations can share a production arm. Normalize
    # the changed arm before requiring a unique site for every decision.
    changed = {key for key,_,b in CASES if b in src}
    for key,a,b in CASES:
        if key in changed:
            src = src.replace(b,a,1)
    for key,a,_ in CASES:
        if src.count(a) != 1:
            raise ValueError(f"missing production rule {key}")
        output.append(f"def {key} : Bool := {str(key not in changed).lower()}")
    if hashlib.sha256(src.encode()).hexdigest() != SHAPE:
        raise ValueError("unrecognized countdown source projection or term shape")
    return "\n".join([*output,"","end NativeProof.CountdownProjection.Source",""])



def compiled():
    directory=ROOT/"crates/ukehi/src/countdown"
    raw=(directory/"source.rs").read_text().replace("//!","//")
    parent=(directory.with_suffix(".rs")).read_text()
    harness=(HERE/"countdown_projection.rs").read_text()
    constants=re.findall(r'^const (?:MAX_DEPTH|LIMIT):[^\n]+;',parent,re.M)
    budget="\n".join([*constants,"type Check = Result<(), &'static str>;",item(parent,"Budget"),
                     "impl Budget {"+item(parent,"visit")+"}"])
    variants=[raw,*[raw.replace(a,b) for _,a,b in CASES]]
    code="mod term {pub use ukehi::term::*;}\n"
    for i,src in enumerate(variants):
        code+=f"mod version{i} {{"+budget+"\nmod source {\n"+src+"\n}\n"+harness+"\n}\n"
    code+="fn main(){assert!(version0::agrees());"+"".join(
        f"assert!(!version{i}::agrees());" for i in range(1,len(variants)))+"}"
    cargo=subprocess.check_output(["cargo","build","--locked","--offline","-p","ukehi","--message-format=json"],
                                  cwd=ROOT,text=True)
    libs={}
    for msg in map(json.loads,cargo.splitlines()):
        if msg["reason"]=="compiler-artifact":
            for file in msg["filenames"]:
                if file.endswith(".rlib"):libs[msg["target"]["name"]]=Path(file)
    with tempfile.TemporaryDirectory(prefix="makoto-countdown-input-") as tmp:
        path=Path(tmp);(path/"main.rs").write_text(code)
        cmd=["rustc","--edition=2021","-Dwarnings",str(path/"main.rs"),"-o",str(path/"check"),
             "-L","dependency="+str(libs["makoto_base"].parent)]
        for k in ["makoto_core","ukehi","makoto_base","makoto_validate"]:
            cmd+=["--extern",f"{k}={libs[k]}"]
        subprocess.run(cmd,check=True)
        subprocess.run([path/"check"],check=True)
    print(f"Compiled the production countdown Core walk and rejected {len(CASES)} changed Rust implementations.")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    p.add_argument("--mutations",action="store_true")
    p.add_argument("--compiled",action="store_true")
    args=p.parse_args()
    s=sources(); output=translate(s)
    if args.write:
        OUTPUT.write_text(output)
    elif OUTPUT.read_text()!=output:
        raise ValueError("countdown source projection changed")
    if args.mutations:
        check_mutations(s,translate,OUTPUT.name,["CountdownProjectionSource","CountdownProjection"],
                        [(a,b,"CountdownProjection") for _,a,b in CASES])
        shapes = [
            *LINKED_DISPATCH_MUTATIONS,
            ("if payload.is_empty()", "if true"),
            ("Match(..) => return Err", "Match(..) if false => return Err"),
            ("Lift(a) | Coerce(a) | View(a) => child(a)?", f"Lift(_) | Coerce(_) | View(_) => {RUST_NODE}(vec![])"),
            ("module: callee.name.module.clone()", 'module: "other".into()'),
            ("self.bound.remove(&b.id);\n                // The termination", "// The termination"),
            ("if self.calls != 0 {", "if false {"),
            ("raw.walk(&src.term(&f.body, 0)?, 0)?;", "let _ = src.term(&f.body, 0)?;"),
            (f"MapEmpty | SetEmpty => {RUST_NODE}(vec![])", "MapEmpty | SetEmpty => Term::True"),
            ("MapDom(s) | SetLen(s) =>", "SetLen(s) => seq_len(child(s)?), MapDom(s) =>"),
            ("SetContains(m, k) =>", "SetContains(k, m) =>"),
            ("MapGet(m, k) |", "MapGet(k, m) |"),
            ("MapInsert(m, k, v) =>", "MapInsert(m, v, k) =>"),
            ("Variant(..) | Tag(_) | Capacity(_) => return Err", "Variant(..) | Tag(_) | Capacity(_) if false => return Err"),
            # Bitwise terms without a machine width keep every operand too.
            ("| Machine(_, _, xs) | BigBits(_, xs) =>", f"| BigBits(_, xs) if xs.is_empty() => {RUST_NODE}(vec![]), Machine(_, _, xs) =>"),
            ("BigBits(MachineOp, Vec<Spec>),", "BigBits(MachineOp, Vec<Spec>, Box<Spec>),"),
        ]
        for old,new in shapes:
            if s.count(old)!=1: raise ValueError(f"nonunique shape mutation {old}")
            try: translate(s.replace(old,new))
            except ValueError as e:
                if "unrecognized countdown" not in str(e): raise
            else: raise ValueError(f"unexpected accepted mutation {new}")
        print(f"Rejected {len(CASES)} altered traversal witnesses and {len(shapes)} changes to the projected Core or dispatch shape.")
    if args.compiled:
        compiled()


if __name__=="__main__": main()
