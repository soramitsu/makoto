"""Extract Ukehi's raw operators and replay tagged evaluations, including failures."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from evidence_decoder import item, require
from ground_mutations import compile_probe
from ground_source import HERE, ROOT, GROUND, arithmetic_source, word_source, update
from ground_shapes import scalar_terms, sequences
from runtime_arithmetic import block


def dispatch(source, syntax):
    variants = re.fullmatch(r"pub enum Op\s*\{([\w,\s]+)\}", block(syntax, "pub enum Op {"))[1]
    ops = [s.strip().lower() for s in variants.split(",") if s.strip()]
    src = block(item(source, "eval"), "match (&a, op) {")
    matches = re.findall(r"((?:\(V::Prop\(\w+\), Op::\w+\)(?: \| )?)+) =>\s*\{?\s*return Some\(V::Prop\((\w+)\)\)", src)
    arms = []
    for patterns, out in matches:
        for value, op in re.findall(r"\(V::Prop\((\w+)\), Op::(\w+)\)", patterns):
            arms.append(f"  | .{op.lower()}, {value} => some {out}")
    if not matches or len(arms) != src.count("Op::"):
        raise ValueError("unhandled short-circuit pattern")
    return ("-- Generated from Ukehi's Op declaration and the short-circuit arms of Eval::eval.\n"
            "namespace NativeProof.RawGround\ninductive Infix where\n  | " + " | ".join(ops) +
            "\n  deriving DecidableEq\ndef short : Infix → Bool → Option Bool\n" +
            "\n".join(arms) + "\n  | _, _ => none\nend NativeProof.RawGround\n")


def shapes(source):
    scalar_terms(source)
    sequences(source)
    word_source(source)
    arithmetic_source(source)
    binary = item(source, "binary")
    require(binary[:binary.index("let (a, b) = (a.number()?")], """
      fn binary(op:Op,a:&V,b:&V)->Option<V>{
      if matches!(op,Op::Eq|Op::Ne)&&a.carrier()==b.carrier(){
      return Some(V::Prop((a==b)==(op==Op::Eq)));}
      if let(V::Prop(a),V::Prop(b))=(a,b){return Some(V::Prop(match op{
      Op::And=>*a&&*b,Op::Or=>*a||*b,Op::Imp=>!*a||*b,Op::Iff=>a==b,_=>return None,}));}""")
    require(item(source, "repeat"), """
      fn repeat(n:u32,value:&V)->Option<V>{let c=value.carrier()?;
      if(n as usize)>=MAX_SIZE{return Some(V::Repeat(c,n,Arc::new(value.clone())));}
      let mut room=MAX_SIZE;value.size(&mut room)?;
      if n as usize*(MAX_SIZE-room)>=MAX_SIZE{return None;}
      Some(V::List(c,vec![value.clone();n as usize].into()))}""")
    require(item(source, "size"), """
      fn size(&self,room:&mut usize)->Option<()>{*room=room.checked_sub(1)?;
      match self{Self::List(Carrier::Int|Carrier::Bool|Carrier::Prop|Carrier::Unit,vs)=>{
      *room=room.checked_sub(vs.len())?;Some(())}
      Self::List(_,vs)=>vs.iter().try_for_each(|v|v.size(room)),
      Self::Record(_,fs)=>fs.iter().try_for_each(|(_,v)|v.size(room)),
      Self::Option(_,Some(v))|Self::Repeat(_,_,v)=>v.size(room),
      Self::Sparse(s)=>{*room=room.checked_sub(1+3*s.changes())?;Some(())}
      _=>Some(()),}}""")
    if not re.search(r'const MAX_SIZE: usize = 4096;', source):
        raise ValueError("raw list size changed")
    allocation=item(source, "default")
    require(allocation[allocation.index("Carrier::Int =>"):allocation.index("Carrier::List")],
            "Carrier::Int=>V::Int(0),Carrier::Bool=>V::Bool(false),Carrier::Unit=>V::Unit,")
    fn = item(source, "eval")
    require(block(fn, "Term::Var(i) => match env.get(i) {"), """
      Term::Var(i)=>match env.get(i){Some(v)=>v.clone(),None=>{self.missing=Some(*i);return None;}}""")
    require(block(fn, "Term::App(head, xs) => {"), """
      Term::App(head,xs)=>{let vs=xs.iter().map(|x|self.eval(x,env,n)).collect::<Option<Vec<_>>>()?;
      match head.as_ref(){Term::Const(f)=>self.builtin(f,&vs)?,
      Term::SpecFn{module,name}=>return self.call(module,name,vs,n),_=>return None,}}""")
    require(block(fn, "Term::ListLit(c, xs) => {"), """
      Term::ListLit(c,xs)=>{if xs.len()>MAX_SIZE{return None;}
      let xs=xs.iter().map(|x|self.eval(x,env,n)).collect::<Option<Vec<_>>>()?;
      if !xs.iter().all(|x|x.carrier().as_ref()==Some(c)){return None;}V::List(c.clone(),xs.into())}""")
    require(item(source, "carrier"), """
      fn carrier(&self)->Option<Carrier>{Some(match self{
      Self::Int(_)=>Carrier::Int,Self::Bool(_)=>Carrier::Bool,Self::Prop(_)=>Carrier::Prop,
      Self::Unit=>Carrier::Unit,Self::Nat(_)=>return None,
      Self::List(c,_)|Self::Repeat(c,_,_)=>Carrier::List(Box::new(c.clone())),
      Self::Sparse(_)=>Carrier::List(Box::new(Carrier::Int)),
      Self::Option(c,_)=>Carrier::Option(Box::new(c.clone())),
      Self::Record(c,_)|Self::Enum(c,_)=>c.clone(),})}""")
    require(item(source, "truth"), """
      fn truth(&self)->Option<bool>{if let Self::Prop(b)=self{Some(*b)}else{None}}""")
    reduce = block(source, "pub(crate) fn reduce(&self, goal: &mut Goal, types: &Datatypes) {")
    require(block(reduce, "if goal.binders.is_empty() && goal.hyps.is_empty() {"), """
      if goal.binders.is_empty()&&goal.hyps.is_empty(){ev.fuel=10_000_000;ev.cache_room=500_000;
      if let Some(V::Prop(result))=ev.run(&goal.claim,&mut Env::new()){
      goal.claim=if result{Term::True}else{Term::False};return;}ev.fuel=180_000;}""")


ACCESS = """
pub fn audit_raw_eval(t: &Term, outer: &[(Bid, Term)]) -> Option<Term> {
    let defs=Bodies::default();
    let types=Datatypes::default();
    let mut ev=Eval{defs:&defs, types:&types, fuel:1_000_000, cache:HashMap::new(),
        cache_room:1024, deferred:false, request:None, missing:None};
    let mut env=Env::new();
    for (i,t) in outer {
        let v=ev.run(t,&mut Env::new())?;
        if env.insert(*i,v).is_some(){return None;}
    }
    ev.run(t,&mut env).map(|v|v.term())
}
fn audit_pick(name: &str) -> bool { std::env::var("RAW_GROUND_MUTATION").ok().as_deref()==Some(name) }
"""

MUTATIONS = [
    ("fresh", "if env.contains_key(&id) {\n            return None;\n        }\n        env.insert",
     'if !audit_pick("fresh") && env.contains_key(&id) { return None; }\n        env.insert'),
    ("branch", "if test { a } else { b }", 'if test != audit_pick("branch") {a} else {b}'),
    ("sorted", "if v.carrier().as_ref() != Some(ty) {\n                        return None;\n                    }\n                }\n                v",
     'if !audit_pick("sorted") && v.carrier().as_ref()!=Some(ty) {return None;}\n                }\n                v'),
    ("bool", "Some(*b)\n        } else {\n            None\n        }\n    }\n    fn size",
     'Some(*b)\n        } else if audit_pick("bool") {if let Self::Bool(b)=self{Some(*b)}else{None}} else {None}\n    }\n    fn size'),
    ("early", "(V::Prop(false), Op::And) => return Some(V::Prop(false))",
     '(V::Prop(false), Op::And) if !audit_pick("early") => return Some(V::Prop(false))'),
    ("elements", "if !xs.iter().all(|x| x.carrier().as_ref() == Some(c)) {",
     'if !audit_pick("elements") && !xs.iter().all(|x| x.carrier().as_ref() == Some(c)) {'),
    ("left_first", "binary(*op, &a, &self.eval(b, env, n)?)?",
     'if audit_pick("left_first") {binary(*op, &self.eval(b,env,n)?, &a)?}else{binary(*op,&a,&self.eval(b,env,n)?)?}'),
]


def compiled(source):
    build = subprocess.check_output(["cargo","build","--offline","--locked","-p","ukehi","--message-format=json"],
                                   cwd=ROOT,text=True)
    libs = {}
    for line in build.splitlines():
        entry = json.loads(line)
        if entry["reason"] == "compiler-artifact":
            for name in entry["filenames"]:
                if name.endswith(".rlib"):
                    libs[entry["target"]["name"]]=Path(name)
    deps=libs["makoto_base"].parent
    with tempfile.TemporaryDirectory(prefix="makoto-raw-terms-") as tmp:
        tmp=Path(tmp)
        src=tmp/"src"
        src.mkdir()
        for key,old,new in MUTATIONS:
            if source.count(old)!=1:
                raise ValueError(f"ambiguous source mutation: {key}")
            source=source.replace(old,new)
        for file in GROUND.parent.iterdir():
            output=src/file.name
            if file==GROUND:
                output.write_text(source+ACCESS)
            elif file.name=="lib.rs":
                output.write_text(file.read_text()+"\npub use ground::audit_raw_eval;\n")
            else:
                output.symlink_to(file, target_is_directory=file.is_dir())
        lib=tmp/"libraw_probe.rlib"
        cmd=["rustc","--edition=2021","--crate-type=rlib","--crate-name","raw_probe",str(src/"lib.rs"),
             "-L","dependency="+str(deps),"-o",str(lib)]
        for name in ["makoto_base","makoto_core","makoto_validate","makoto_interp","num_bigint","num_traits","serde","serde_json"]:
            cmd.extend(["--extern",name+"="+str(libs[name])])
        subprocess.run(cmd,check=True,env={**os.environ,"CARGO_MANIFEST_DIR":str(GROUND.parent.parent)})
        exe=tmp/"observe"
        compile_probe(HERE/"raw_ground.rs",exe,lib,deps)
        def observe(key):
            return subprocess.check_output([exe],text=True,env={**os.environ,"RAW_GROUND_MUTATION":key})
        baseline=observe("off")
        for key,_,_ in MUTATIONS:
            if observe(key)==baseline:
                raise ValueError(f"mutation preserved the entire observed result: {key}")
        return baseline


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--cases",action="store_true")
    args=parser.parse_args()
    source=GROUND.read_text()
    shapes(source)
    update(HERE/"RawGroundSource.lean", dispatch(source,(GROUND.parent/"term.rs").read_text()),args.write)
    if args.cases:
        cases=compiled(source)
        update(HERE/"RawGroundCases.lean",cases,args.write)
        n = cases.count("example : machine")
        print(f"{n} raw evaluations and {cases.count('example :') - n} original printed expressions checked; all seven independent Rust mutations changed a result.")


if __name__=="__main__":
    main()
