"""Qualify the walk of Ukehi's complete regenerated termination declaration."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path
from assumption_ledger import item
from countdown_projection import LINKED_DISPATCH_MUTATIONS
from source_mutations import check_mutations

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
OUTPUT=HERE/"CountdownEmittedSource.lean"
SHAPE="a4f9aefe251b7fcd9c2ddac5b59ab17aadb34e7b15236b092a1cf94318d5a0bf"
CASES=[
    ("strictRhs","Bool","true","false","let rhs = self.walk(v, depth)?;","let rhs = self.intern(Symbol::Unknown); let _ = v;"),
    ("guardWork","Bool","true","false","let guard = self.walk(c, depth)?;","let guard = self.intern(Symbol::Unknown); let _ = c;"),
    ("updateValue","Bool","true","false","self.walk(b, depth)?;\n                Symbol::Unknown","let _ = b;\n                Symbol::Unknown"),
    ("fallbackHead","Bool","true","false","self.walk(head, depth)?;","let _ = head;"),
    ("matchArms","Bool","true","false","for (_, a) in arms {\n                    self.walk(a, depth)?;","for (_, a) in arms {\n                    let _ = a;"),
    ("fields","Bool","true","false","for (_, f) in fields {\n                    self.walk(f, depth)?;","for (_, f) in fields {\n                    let _ = f;"),
    ("tick","Nat","1","0","self.calls += 1;","self.calls += 0;"),
]


def source():
    files={"ukehi/src/countdown/descent.rs":["walk","new","scoped","check_requires","intern","descent","Symbol","Measure"],
           "ukehi/src/countdown.rs":["assess","measure","visit","from_program"],
           "ukehi/src/term.rs":["Term","Carrier","Pat"],
           "ukehi/src/defs.rs":["definition","termination_components"]}
    result=[]
    for path,names in files.items():
        text=(ROOT/"crates"/path).read_text()
        result.extend(f"// {path}::{n}\n"+item(text,n) for n in names)
    return "\n".join(result)


def extract(s):
    result=["-- Generated from the real emitted-term walker by countdown_emitted.py.",
            "namespace NativeProof.CountdownEmitted.Source",""]
    for name,kind,good,bad,a,b in CASES:
        changed=b in s
        if changed:s=s.replace(b,a,1)
        if s.count(a)!=1:raise ValueError(f"ambiguous production code for {name}")
        result.append(f"def {name} : {kind} := {bad if changed else good}")
    if hashlib.sha256(s.encode()).hexdigest()!=SHAPE:
        raise ValueError("unrecognized emitted declaration, walker, or dispatch")
    return "\n".join([*result,"","end NativeProof.CountdownEmitted.Source",""])


def compiled():
    raw=(ROOT/"crates/ukehi/src/countdown/descent.rs").read_text().replace("//!","//")
    parent=(ROOT/"crates/ukehi/src/countdown.rs").read_text()
    common="\n".join([*re.findall(r"^const (?:ARG|GUARD|LIMIT|MAX_DEPTH|MAX_NODES):[^\n]+;",parent,re.M),
                      "type Check = Result<(), &'static str>;",item(parent,"Budget"),"impl Budget {"+item(parent,"visit")+"}"])
    fixture=(HERE/"countdown_emitted.rs").read_text()
    code="mod term {pub use ukehi::term::*;}\n"
    for i,s in enumerate([raw,*[raw.replace(a,b) for _,_,_,_,a,b in CASES]]):
        code+=f"mod v{i} {{"+common+"\nmod descent {"+s+"\n}\n"+fixture+"\n}\n"
    code+="fn main(){assert!(v0::agrees());"+"".join(
        f"assert!(!v{i+1}::agrees());" for i in range(len(CASES)))+"}"
    cargo=subprocess.check_output(["cargo","build","--offline","--locked","-p","ukehi","--message-format=json"],cwd=ROOT,text=True)
    libs={}
    for msg in map(json.loads,cargo.splitlines()):
        if msg["reason"]=="compiler-artifact":
            for f in msg["filenames"]:
                if f.endswith(".rlib"):libs[msg["target"]["name"]]=Path(f)
    with tempfile.TemporaryDirectory(prefix="makoto-countdown-emitted-") as tmp:
        p=Path(tmp);(p/"main.rs").write_text(code)
        cmd=["rustc","--edition=2021","-Dwarnings",str(p/"main.rs"),"-L","dependency="+str(libs["makoto_base"].parent),
             "--extern","ukehi="+str(libs["ukehi"]),"--extern","makoto_core="+str(libs["makoto_core"]),"-o",str(p/"check")]
        subprocess.run(cmd,check=True);subprocess.run([p/"check"],check=True)
    print("Compiled the complete Rust emitted-term checker and distinguished seven changed walkers.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for flag in ["write","mutations","compiled"]:parser.add_argument("--"+flag,action="store_true")
    args=parser.parse_args();s=source();out=extract(s)
    if args.write:OUTPUT.write_text(out)
    elif OUTPUT.read_text()!=out:raise ValueError("changed emitted-walker projection")
    if args.mutations:
        check_mutations(s,extract,OUTPUT.name,["CountdownEmittedSource","CountdownEmitted"],
                        [(a,b,"CountdownEmitted") for _,_,_,_,a,b in CASES])
        shapes = [
            *LINKED_DISPATCH_MUTATIONS,
            ("&self.own.module == module && &self.own.name == name","&self.own.name == name"),
            ("self.descent(&keys)?;","let _ = &keys;"),
            ("self.scoped(guard, false, b, depth)?;","self.scoped(guard, true, b, depth)?;"),
            ("self.facts.truncate(mark);","let _ = mark;"),
            ("self.env.remove(&b.id);","let _ = b.id;"),
            ('Term::Hole => return Err("unresolved term hole in countdown declaration")','Term::Hole => Symbol::Unknown'),
            ("logic.walk(&def.body, 0)","logic.walk(&expected, 0)"),
            ("raw.calls != logic.calls","false"),
        ]
        for a,b in shapes:
            if s.count(a)!=1:raise ValueError(f"ambiguous mutation {a}")
            try: extract(s.replace(a,b))
            except ValueError as e:
                if "unrecognized emitted" not in str(e):raise
            else:raise ValueError(f"unexpected accepted mutation {b}")
        print(f"Rejected {len(CASES)} altered traversal rules and {len(shapes)} changes to recursion, scope, dispatch or closure checks.")
    if args.compiled:compiled()


if __name__=="__main__":main()
