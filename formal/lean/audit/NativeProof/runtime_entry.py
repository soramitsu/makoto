"""Match the checked kernel's Rust invocation, resource and outcome gates."""

import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from runtime_arithmetic import block
from runtime_frames import check_frames, compact, exact as frame_method
from runtime_rvalues import RVALUE_SIGNATURE

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


# Shared with the token-based checks of the complete initializers.
INTERPRETER_INIT = """Interpreter { program, limits: Limits::default(), explicit_call_depth: false,
    check_contracts: true, constants: OnceLock::new(), coverage: None, options: RunOptions::default(), }"""
MACHINE_FROM_API = """let mut machine = exec::Machine::with_options(
    self.program, self.limits, self.check_contracts, self.coverage(), &self.options);
    machine.explicit_call_depth = self.explicit_call_depth;
    machine"""
MACHINE_INIT = """
        let alloc_seed=match options.alloc_failure{AllocFailure::Seed(s)=>s,_=>0,};
        Machine{p,limits,explicit_call_depth:true,check,reduction:None,coverage,input:None,stream:None,err_stream:None,out:Vec::new(),err:Vec::new(),
            steps:0,workspace_bytes:0,rec:Recorder{max:limits.max_records,..Recorder::default()},
            memo:Memo::default(),mut_entry_needed:BTreeMap::new(),owning_locals:Vec::new(),consts:BTreeMap::new(),
            integers:BTreeMap::new(),
            alloc_failure:options.alloc_failure,failure_positions:None,alloc_rng:crate::sched::SplitMix64::new(alloc_seed^0xa110_c0de),
            allocations:0,layouts:crate::layout::Layouts::default(),
            world:options.world.clone(),world_pos:crate::world::Cursor::default(),
            sched:Sched::new(options.sched_seed),cur:TaskMeta::main(),}
    """


def lift(machine, api, value, kernel):
    machine = re.sub(r"//[^\n]*", "", machine)
    scheduler = (ROOT / "crates/makoto-interp/src/sched.rs").read_text()
    scheduler = re.sub(r"//[^\n]*", "", scheduler)

    def body(src, sig):
        return compact(re.sub(r"//[^\n]*", "", block(src, sig)[len(sig) : -1]))

    def exact(src, sig, expected):
        if body(src, sig) != compact(expected):
            raise ValueError(f"unsupported source implementation of {sig}")

    exact(
        machine,
        "pub(crate) fn bind_arguments<'p>(p: &Program, f: FnId, args: &'p [Value], ghost_args: &[SpecValue]) -> Result<Vec<Slot<'p>>, Error> {",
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
        else{let v=a.next().unwrap_or(&Value::Unit);
        if !fits(p,v,ty){return Err(Error::BadArguments(format!("argument {k} of {} does not fit its type",func.name)));}
        slots.push(if prm.mode==ParamMode::Ref && matches!(v,Value::Struct(..)){
            Slot::Borrowed(v)
        }else{Slot::Val(v.clone())});}} Ok(slots)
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
        "fn machine(&self) -> exec::Machine<'_> {",
        MACHINE_FROM_API,
    )
    exact(
        api,
        "pub fn with_contract_checking(mut self, on: bool) -> Self {",
        "self.check_contracts=on;self",
    )
    exact(
        machine,
        "pub(crate) fn run_function(mut self, fid: FnId, params: Vec<Slot<'p>>, check_requires: bool) -> Result<Run, Error> {",
        """
        let f=self.p.fns.get(fid.index()).ok_or(Error::NoSuchFunction(fid))?;
        if self.check && check_requires {let env=Env::new(&params,Some(&params));
        self.check_clauses(&env,&f.requires,&f.name,CheckLoc::Entry,CheckClass::Precondition,0,&[]);}
        match self.run_main(fid,params){Ok((v,finals))=>{
        let referents=f.params.iter().enumerate().map(|(k,prm)|match prm.mode{
        ParamMode::RefMut=>finals.get(k).and_then(Slot::value).cloned(),_=>None,}).collect();
        Ok(self.finish(Outcome::Returned(v),referents))}
        Err(Abort::Fault(fault))=>Ok(self.finish(Outcome::Fault(fault),Vec::new())),
        Err(Abort::Limit(l))=>Ok(self.finish(Outcome::ResourceLimit(l),Vec::new())),
        Err(Abort::Inconclusive(m))=>Ok(self.finish(Outcome::Inconclusive(m),Vec::new())),
        Err(Abort::Internal(m))=>Err(Error::Internal(m)),Err(Abort::Io(e))=>Err(Error::Io(e)),}
        """,
    )
    exact(
        machine,
        "fn finish(self, outcome: Outcome, referents: Vec<Option<Value>>) -> Run {",
        """Run {outcome,output:self.out,stderr:self.err,violations:self.rec.violations,unknown:self.rec.unknown,
        domain_violations:self.rec.domain,conformance:self.rec.conformance,stats:self.rec.stats,
        dropped_records:self.rec.dropped,steps:self.steps,referents,allocations:self.allocations,tasks_spawned:self.sched.spawned,}""",
    )
    frame_method(api, "pub fn new(program:", """
        makoto_validate::validate_partial(program).map_err(Error::IllFormed)?;
        Ok(Self::unvalidated(program))
    """)
    frame_method(api, "fn unvalidated(program:", INTERPRETER_INIT)
    frame_method(api, "fn coverage(&self)", "self.coverage.as_ref()")
    frame_method(machine, "fn with_options(", MACHINE_INIT)
    # Entry starts at depth zero. The single-task fragment cannot switch.
    # Nested calls, return slots and loop continuations are checked in full.
    frame_method(scheduler, "fn main() -> Self", "Self::new(MAIN_TASK)")
    frame_method(scheduler, "fn new(id: TaskId)", """
        TaskMeta{id,wait:Wait::Ready,wake_dst:None,wake_value:None,permit:false,cancelled:false,
        detached:false,done:false,result:None,}
    """)
    frame_method(scheduler, "fn run_main(", """
        if self.limits.max_call_depth==0{return Err(Abort::Limit(crate::ResourceLimit::CallDepth(0)));}
        let frame=self.enter(fid,params,None)?;
        let mut frames=vec![frame];
        self.cur=TaskMeta::main();
        loop{match self.run_frames(&mut frames)?{
            Event::Returned(v,finals)=>{
                if self.cur.id==MAIN_TASK{return Ok((v,finals));}
                self.finish_task(v);frames=self.reschedule(None)?;
            }
            Event::Switch=>frames=self.reschedule(Some(frames))?,
        }}
    """)
    check_frames(machine)
    for signature, prefix, dispatch, suffix in [
        (
            "fn stmt(&mut self, fr: &mut Frame<'p>, s: &'p Stmt) -> X<Step<'p>> {",
            "if let Some(coverage)=self.coverage {coverage.record(s);}",
            "match &s.kind {",
            "",
        ),
        (
            RVALUE_SIGNATURE,
            "",
            "match rv {",
            ".map(Slot::Val)",
        ),
    ]:
        contents = block(machine, signature)[len(signature) : -1]
        if compact(contents) != compact(prefix + block(contents, dispatch) + suffix):
            raise ValueError("changed execution before or after the Core opcode")
    # The kernel gets two arrays and a scalar. No input can enter the
    # borrowed-struct branch or append an indirect child to the work list.
    # Check the driver and the arms together, including each scalar element.
    exact(value, "pub fn fits(p: &Program, v: &Value, t: &Ty) -> bool {", """
        let mut pending = Vec::new();
        if !shape(p, v, t, &mut pending) { return false; }
        while let Some((values, ty)) = pending.pop() {
            if !values.iter().all(|x| shape(p, x, ty, &mut pending)) { return false; }
        }
        true
    """)
    exact(value, "pub(crate) fn strip<'t>(p: &'t Program, t: &'t Ty) -> &'t Ty {", """
        let mut cur = t;
        for _ in 0..=p.types.len() {
            match cur {
                Ty::Refined(id) => match p.types.get(id.index()) {
                    Some(TypeDef::Refine(r)) => cur = &r.base,
                    _ => return cur,
                },
                _ => return cur,
            }
        }
        cur
    """)
    exact(value, "fn shape<'a>(p: &'a Program, v: &'a Value, t: &'a Ty, pending: &mut Vec<(&'a [Value], &'a Ty)>) -> bool {", """
        match (strip(p, t), v) {
            (Ty::Unit, Value::Unit) | (Ty::Bool, Value::Bool(_)) => true,
            (Ty::BigInt, Value::BigInt(_, false)) => true,
            (Ty::BigUint, Value::BigInt(x, true)) => !x.is_negative(),
            (Ty::Int(it), Value::Int(x, vt)) => it == vt && it.contains(*x),
            (Ty::Int(it), Value::Big(x, vt)) => it == vt && it.contains_big(x) && x.to_i128().is_none(),
            (Ty::Enum(id), Value::Enum(id2, i)) => {
                id == id2 && matches!(p.types.get(id.index()), Some(TypeDef::Enum(e))
                    if (*i as usize) < e.variants.len() && e.payload(*i).is_empty())
            }
            (Ty::Enum(id), Value::Variant(id2, i, xs)) => {
                id == id2 && !xs.is_empty() && matches!(p.types.get(id.index()), Some(TypeDef::Enum(e))
                    if (*i as usize) < e.variants.len() && e.payload(*i).len() == xs.len()
                        && e.payload(*i).iter().zip(xs).all(|(t, x)| shape(p, x, t, pending)))
            }
            (Ty::Array(e, n), Value::Array(xs)) => xs.len() == *n as usize && xs.iter().all(|x| shape(p, x, e, pending)),
            (Ty::Slice(e), Value::Array(xs)) => xs.iter().all(|x| shape(p, x, e, pending)),
            (Ty::Vec(e), Value::Vec(xs, cap)) => { pending.push((xs, e)); xs.len() as u64 <= *cap }
            (Ty::Box(e), Value::Box(x)) => { pending.push((std::slice::from_ref(x.as_ref()), e)); true }
            (Ty::Shared(e), Value::Shared(x)) => { pending.push((std::slice::from_ref(x.as_ref()), e)); true }
            (Ty::Mutex(_), Value::Mutex(_)) | (Ty::Atomic(_), Value::Atomic(_)) | (Ty::Task(_), Value::Task(_)) => true,
            (Ty::Option(e), Value::Option(o)) => o.as_ref().is_none_or(|x| shape(p, x, e, pending)),
            (Ty::Struct(id), Value::Struct(id2, xs)) => {
                id == id2 && matches!(p.types.get(id.index()), Some(TypeDef::Struct(s))
                    if s.fields.len() == xs.len() && s.fields.iter().zip(xs).all(|(f, x)| shape(p, x, &f.ty, pending)))
            }
            _ => false,
        }
    """)
    # The host sees one distinguished successful variant. Pin the complete
    # conversion from its returned outcome; every other variant is an error.
    cfg = compact(kernel)
    if not cfg.endswith("}"):
        raise ValueError("incomplete kernel source")
    calls = [
        "let interpreter=Interpreter::new(program).map_err(|e|e.to_string())?.with_contract_checking(false);",
        ".run_function(kernel.contradiction,&args,&[],&mutstd::io::sink()).map_err(|e|e.to_string())?;",
        'matchrun.outcome{Outcome::Returned(Value::Bool(verdict))=>Ok(verdict),other=>Err(format!("embedded arithmetic checker did not return a verdict: {other:?}")),}',
    ]
    if not all(compact(c) in cfg for c in calls):
        raise ValueError("changed kernel dispatch or fail-closed outcome")
    tick = re.fullmatch(
        r"self.steps\+=1;ifself.steps(>=|>)self.limits.max_steps\{returnErr\(Abort::Limit\(ResourceLimit::Steps\(self.limits.max_steps\)\)\);\}Ok\(\(\)\)",
        body(machine, "fn tick(&mut self) -> X<()> {"),
    )
    # check_frames verifies depth = frames.len() + folds.depth() and the
    # fold dispatch. Ordinary calls always apply the depth gate, even with
    # the default limit, independently of the specialized fold policy.
    depth = re.fullmatch(
        r"ifdepth(>=|>)self\.limits\.max_call_depthasusize\{returnErr\(Abort::Limit\(ResourceLimit::CallDepth\(self\.limits\.max_call_depth\)\)\);\}frames\.push\(\*callee\);",
        body(machine, "Step::Call(callee) => {"),
    )
    if not tick or not depth:
        raise ValueError("unsupported step or call-depth check")
    defaults = [
        re.findall(rf"{field}:\s*([\d_]+),", api)
        for field in ("max_steps", "max_call_depth")
    ]
    if any(len(vals) != 1 for vals in defaults):
        raise ValueError("unsupported default limits")
    return (tuple(int(vals[0]) for vals in defaults), tick[1], depth[1])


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
        (machine.replace("prm.mode == ParamMode::Ref && matches!(v, Value::Struct(..))",
                         "prm.mode == ParamMode::Ref"), api, value, kernel),
        (machine, api.replace("machine.explicit_call_depth = self.explicit_call_depth;",
                             "machine.explicit_call_depth = true;"), value, kernel),
        (machine, api, value.replace("if !shape(p, v, t, &mut pending)", "if false"), kernel),
        (machine, api, value.replace("if !values.iter().all(|x| shape(p, x, ty, &mut pending))",
                                   "if false"), kernel),
        (machine, api, value.replace("xs.len() == *n as usize && xs.iter().all(|x| shape(p, x, e, pending))",
                                   "xs.len() == *n as usize"), kernel),
        (machine.replace("reduction: None,", "reduction: Some((FnId(0), BTreeMap::new())),"), api, value, kernel),
        (machine.replace("layouts: crate::layout::Layouts::default(),", ""), api, value, kernel),
        (machine.replace("integers: BTreeMap::new(),", ""), api, value, kernel),
        (machine.replace("failure_positions: None,", ""), api, value, kernel),
        (machine.replace("matches!(v, Value::Struct(..))", "matches!(v, Value::Array(..))"), api, value, kernel),
        (machine, api.replace("machine.explicit_call_depth = self.explicit_call_depth;", ""), value, kernel),
        (machine.replace("if depth >= self.limits.max_call_depth as usize",
                         "if self.explicit_call_depth && depth >= self.limits.max_call_depth as usize"),
         api, value, kernel),
        (machine, api, value.replace("(Ty::Slice(e), Value::Array(xs)) => xs.iter().all(|x| shape(p, x, e, pending))",
                                     "(Ty::Slice(e), Value::Array(xs)) => true"), kernel),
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
        # Neither type has the other's values.
        (machine, api, value.replace("(Ty::BigInt, Value::BigInt(_, false)) => true,",
                                     "(Ty::BigInt | Ty::Int(_), Value::BigInt(..)) => true,"), kernel),
        (machine, api, value.replace("(Ty::BigUint, Value::BigInt(x, true)) => !x.is_negative(),",
                                     "(Ty::BigUint, Value::BigInt(..)) => true,"), kernel),
    ]
    attempts.append(
        (
            machine.replace(
                "let frame = self.enter(*fid, params, Some(pending))?;",
                "return Ok(Step::Next); let frame = self.enter(*fid, params, Some(pending))?;",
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
        f"Matched argument binding, production invocation and outcome gates. Rejected {len(attempts)} controls "
        "and lifted the wrong step limit."
    )


if __name__ == "__main__":
    main()
