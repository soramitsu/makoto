"""Match the checked kernel's Rust invocation, resource and outcome gates."""

import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from runtime_arithmetic import block
from runtime_frames import compact

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def lift(machine, api, value, kernel):
    def body(src, sig):
        return compact(re.sub(r"//[^\n]*", "", block(src, sig)[len(sig) : -1]))

    def exact(src, sig, expected):
        if body(src, sig) != compact(expected):
            raise ValueError(f"unsupported source implementation of {sig}")

    exact(
        machine,
        "pub(crate) fn bind_arguments(p: &Program, f: FnId, args: &[Value], ghost_args: &[SpecValue]) -> Result<Vec<Slot>, Error> {",
        """
        let func=p.fns.get(f.index()).ok_or(Error::NoSuchFunction(f))?;
        if func.intrinsic.is_some() {return Err(Error::BadArguments(format!("{} is an intrinsic",func.name)));}
        let nvalue=func.params.iter().filter(|x|x.mode!=ParamMode::Ghost).count();
        let nghost=func.params.len()-nvalue;
        if args.len()!=nvalue || ghost_args.len()!=nghost {return Err(Error::BadArguments(format!(
        "{} takes {nvalue} executable and {nghost} ghost arguments, given {} and {}",func.name,args.len(),ghost_args.len())));}
        let(mut a,mut g)=(args.iter(),ghost_args.iter());let mut slots=Vec::new();
        for(k,prm) in func.params.iter().enumerate(){let ty=&func.locals[prm.local.index()].ty;
        if prm.mode==ParamMode::Ghost{slots.push(Slot::Ghost(g.next().cloned().unwrap_or(SpecValue::Unit)));}
        else{let v=a.next().cloned().unwrap_or(Value::Unit);
        if !fits(p,&v,ty){return Err(Error::BadArguments(format!("argument {k} of {} does not fit its type",func.name)));}
        slots.push(Slot::Val(v));}} Ok(slots)
        """,
    )
    exact(
        api,
        "pub fn run_function(&self, f: FnId, args: &[Value], ghost_args: &[SpecValue], sink: &mut dyn Write) -> Result<Run, Error> {",
        """
        let slots=exec::bind_arguments(self.program,f,args,ghost_args)?;
        let run=on_big_stack(move ||self.machine().run_function(f,slots,true))??;
        sink.write_all(&run.output).map_err(Error::Io)?;Ok(run)
        """,
    )
    exact(
        api,
        "fn machine(&self) -> exec::Machine<'p> {",
        "exec::Machine::new(self.program,self.limits,self.check_contracts)",
    )
    exact(
        api,
        "pub fn with_contract_checking(mut self, on: bool) -> Self {",
        "self.check_contracts=on;self",
    )
    exact(
        machine,
        "pub(crate) fn run_function(mut self, fid: FnId, params: Vec<Slot>, check_requires: bool) -> Result<Run, Error> {",
        """
        let f=self.p.fns.get(fid.index()).ok_or(Error::NoSuchFunction(fid))?;
        if self.check && check_requires {let env=Env::new(&params,Some(&params));
        self.check_clauses(&env,&f.requires,&f.name,CheckLoc::Entry,CheckClass::Precondition,0,&[]);}
        match self.call_function(fid,params){Ok((v,finals))=>{
        let referents=f.params.iter().enumerate().map(|(k,prm)|match(prm.mode,finals.get(k)){
        (ParamMode::RefMut,Some(Slot::Val(v)))=>Some(v.clone()),_=>None,}).collect();
        Ok(self.finish(Outcome::Returned(v),referents))}
        Err(Abort::Fault(fault))=>Ok(self.finish(Outcome::Fault(fault),Vec::new())),
        Err(Abort::Limit(l))=>Ok(self.finish(Outcome::ResourceLimit(l),Vec::new())),
        Err(Abort::Internal(m))=>Err(Error::Internal(m)),Err(Abort::Io(e))=>Err(Error::Io(e)),}
        """,
    )
    exact(
        machine,
        "fn finish(self, outcome: Outcome, referents: Vec<Option<Value>>) -> Run {",
        """Run {outcome, output:self.out,violations:self.rec.violations,unknown:self.rec.unknown,
        domain_violations:self.rec.domain,stats:self.rec.stats,dropped_records:self.rec.dropped,steps:self.steps,referents,}""",
    )
    # Restrict the actual call method to the four verified declarations:
    # there are no intrinsics, ghosts or scratch arguments, and contracts
    # are disabled. Compare the entire remaining method in source order.
    call_sig = "fn call(&mut self, fr: &mut Frame<'p>, s: &Stmt, dst: Option<LocalId>, callee: &Callee, args: &[Arg], ghost_args: &[Spec]) -> X<()> {"
    call = re.sub(r"//[^\n]*", "", block(machine, call_sig)[len(call_sig) : -1])
    for dead in [
        "if let Some(i) = target.intrinsic {",
        "for g in ghost_args {",
        "if self.check {",
        "Some(Arg::Scratch(n)) => {",
    ]:
        call = call.replace(block(call, dead), "")
    residual = """
        let p=self.p;let Callee::Fn(fid)=callee;
        let Some(target)=p.fns.get(fid.index()) else{return internal("no such callee")};
        let mut ghost_vals:Vec<Slot>=Vec::with_capacity(ghost_args.len());
        let mut params:Vec<Slot>=Vec::with_capacity(target.params.len());
        let mut writeback:Vec<(usize,&Place)>=Vec::new();let initial_workspace=self.workspace_bytes;
        let(mut a,mut g)=(args.iter(),ghost_vals.into_iter());
        for(k,prm)in target.params.iter().enumerate(){let slot=match prm.mode{
          ParamMode::Ghost=>g.next().unwrap_or(Slot::GhostUnknown("missing ghost argument".into())),
          _=>match a.next(){
            Some(Arg::Value(o))=>Slot::Val(self.operand(fr,o)?),
            Some(Arg::Shared(pl))=>Slot::Val(Self::read_place(fr,pl)?),
            Some(Arg::Mut(pl))=>{writeback.push((k,pl));Slot::Val(Self::read_place(fr,pl)?)}
            None=>return internal("missing argument"),
          },};params.push(slot);}
        let result=self.call_function(*fid,params);self.workspace_bytes=initial_workspace;let(v,finals)=result?;
        for(k,pl)in writeback{match finals.get(k){Some(Slot::Val(x))=>Self::write_place(fr,pl,x.clone())?,
          _=>return internal("a &mut referent has no value at return"),}}
        if let Some(d)=dst{fr.slots[d.index()]=Slot::Val(v);}Ok(())
    """
    if compact(call) != compact(residual):
        raise ValueError("changed call construction, execution or restoration")
    # Reject statements before or after the dispatch in the selected methods.
    for signature, dispatch in [
        (
            "fn stmt(&mut self, fr: &mut Frame<'p>, s: &'p Stmt) -> X<Flow> {",
            "match &s.kind {",
        ),
        (
            "fn rvalue(&mut self, fr: &mut Frame<'p>, s: &Stmt, dst: LocalId, rv: &Rvalue) -> X<Value> {",
            "match rv {",
        ),
    ]:
        contents = re.sub(
            r"//[^\n]*", "", block(machine, signature)[len(signature) : -1]
        )
        if compact(contents) != compact(block(contents, dispatch)):
            raise ValueError("changed execution before or after the Core opcode")
    fits = body(value, "pub fn fits(p: &Program, v: &Value, t: &Ty) -> bool {")
    for arm in [
        "(Ty::Unit,Value::Unit)|(Ty::Bool,Value::Bool(_))=>true,",
        "(Ty::Int(it),Value::Int(x,vt))=>it==vt&&it.contains(*x),",
        "(Ty::Array(e,n),Value::Array(xs))=>xs.len()==*n as usize && xs.iter().all(|x|fits(p,x,e)),",
        "(Ty::Slice(e),Value::Array(xs))=>xs.iter().all(|x|fits(p,x,e)),",
    ]:
        if compact(arm) not in fits:
            raise ValueError("changed kernel argument fit test")
    # The host sees one distinguished successful variant. Pin the complete
    # conversion from its returned outcome; every other variant is an error.
    cfg = compact(kernel)
    if not cfg.endswith("}"):
        raise ValueError("incomplete kernel source")
    calls = [
        ".with_contract_checking(false)",
        ".run_function(kernel.contradiction,&args,&[],&mutstd::io::sink()).map_err(|e|e.to_string())?;",
        'matchrun.outcome{Outcome::Returned(Value::Bool(verdict))=>Ok(verdict),other=>Err(format!("embedded arithmetic checker did not return a verdict: {other:?}")),}',
    ]
    if not all(compact(c) in cfg for c in calls):
        raise ValueError("changed kernel dispatch or fail-closed outcome")
    tick = re.fullmatch(
        r"self.steps\+=1;ifself.steps(>=|>)self.limits.max_steps\{returnErr\(Abort::Limit\(ResourceLimit::Steps\(self.limits.max_steps\)\)\);\}Ok\(\(\)\)",
        body(machine, "fn tick(&mut self) -> X<()> {"),
    )
    depth = re.findall(
        r"ifself.depth(>=|>)self.limits.max_call_depth\{returnErr\(Abort::Limit\(ResourceLimit::CallDepth\(self.limits.max_call_depth\)\)\);\}self.depth\+=1;",
        compact(machine),
    )
    if not tick or len(depth) != 1:
        raise ValueError("unsupported step or call-depth check")
    defaults = [
        re.findall(rf"{field}:\s*([\d_]+),", api)
        for field in ("max_steps", "max_call_depth")
    ]
    if any(len(vals) != 1 for vals in defaults):
        raise ValueError("unsupported default limits")
    return (tuple(int(vals[0]) for vals in defaults), tick[1], depth[0])


def main():
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--write", action="store_true")
    args = opts.parse_args()
    interp = ROOT / "crates/makoto-interp/src"
    machine, api, value = [
        (interp / name).read_text() for name in ["exec.rs", "lib.rs", "value.rs"]
    ]
    kernel = (ROOT / "crates/kamotsu/src/native_proof/kernel.rs").read_text()
    limits, tick, depth = lift(machine, api, value, kernel)
    wrong = machine.replace(
        "if self.steps > self.limits.max_steps",
        "if self.steps >= self.limits.max_steps",
    )
    _, wrong_tick, _ = lift(wrong, api, value, kernel)
    if wrong_tick == tick:
        raise ValueError("step mutant was not observed")
    attempts = [
        (
            machine.replace(
                "Outcome::Fault(fault), Vec::new()",
                "Outcome::Returned(Value::Bool(true)), Vec::new()",
            ),
            api,
            value,
            kernel,
        ),
        (machine, api, value, kernel.replace("=> Ok(verdict)", "=> Ok(!verdict)")),
        (
            machine,
            api,
            value.replace("it == vt && it.contains(*x)", "it == vt || it.contains(*x)"),
            kernel,
        ),
    ]
    attempts.append(
        (
            machine.replace(
                "let result = self.call_function(*fid, params);",
                "return Ok(()); let result = self.call_function(*fid, params);",
            ),
            api,
            value,
            kernel,
        )
    )
    for modified in attempts:
        try:
            lift(*modified)
        except ValueError:
            continue
        raise ValueError("source control was not rejected")
    symbols = {">=": "≥", ">": ">"}
    text = f"""-- Generated from the production invocation by runtime_entry.py.
namespace NativeProof.RuntimeEntry

def maxSteps : Nat := {limits[0]}
def maxDepth : Nat := {limits[1]}
def step (used limit : Nat) : Option Nat :=
  if used + 1 {symbols[tick]} limit then none else some (used+1)
def wrongStep (used limit : Nat) : Option Nat :=
  if used + 1 {symbols[wrong_tick]} limit then none else some (used+1)
def enter (depth limit : Nat) : Option Nat :=
  if depth {symbols[depth]} limit then none else some (depth+1)

end NativeProof.RuntimeEntry
"""
    out = HERE / "RuntimeEntrySource.lean"
    if args.write:
        out.write_text(text)
    elif out.read_text() != text:
        raise ValueError("changed invocation or resource gates; regenerate and recheck")
    print(
        "Matched argument binding, production invocation and outcome gates; rejected four controls and lifted the wrong step limit."
    )


if __name__ == "__main__":
    main()
