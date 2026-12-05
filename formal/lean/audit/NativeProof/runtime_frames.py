"""Translate the production interpreter's local stores and bounds statement arms."""

import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from runtime_arithmetic import block

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def compact(s):
    # This subset has no strings containing whitespace apart from diagnostics.
    return re.sub(r"\s+", "", s)


def translated(source):
    read = compact(block(source, "fn slot_value<'a>(fr: &'a Frame, l: LocalId) -> X<&'a Value> {"))
    if read != (
        "fnslot_value<'a>(fr:&'aFrame,l:LocalId)->X<&'aValue>{"
        "matchfr.slots.get(l.index()){Some(Slot::Val(v))=>Ok(v),"
        '_=>internal(format!("{}:local#{}hasnoexecutablevalue",fr.f.name,l.0)),}}'
    ):
        raise ValueError("unsupported executable slot read")

    def arm(signature, pattern):
        text = compact(block(source, signature))
        m = re.fullmatch(re.escape(compact(signature)) + pattern + r"\}", text)
        if not m:
            raise ValueError(f"unsupported Rust {signature}")
        return m

    arm(
        "StmtKind::Let { dst, rv } => {",
        r"letv=self\.rvalue\(fr,s,\*dst,rv\)\?;fr\.slots\[dst\.index\(\)\]=Slot::Val\(v\);Ok\(Flow::Normal\)",
    )
    bound = arm(
        "StmtKind::BoundsCheck { dst, index, place } => {",
        r"let\(i,_\)=Self::int_of\(&self\.operand\(fr,index\)\?\)\?;letlen=Self::array_len\(fr,place\)\?;"
        r"ifi(<|<=)0\|\|i(>=|>)lenasi128\{returnErr\(Self::fault\(fr,s,FaultClass::Bounds\)\);\}"
        r"fr\.slots\[dst\.index\(\)\]=Slot::Val\(Value::Int\((i|lenasi128),IntTy::(Usize|U64)\)\);Ok\(Flow::Normal\)",
    )
    arm(
        "StmtKind::Assign { place, src } => {",
        r"letv=self\.operand\(fr,src\)\?;Self::write_place\(fr,place,v\)\?;Ok\(Flow::Normal\)",
    )
    # The restricted place representation admits an unprojected local or
    # one integer-index projection. Check the ordering across phases too:
    # all indices refer to the old frame, before mutable access to its root.
    # Match the complete projection loops, including their existing fallbacks.
    # The checked Core permits zero or one Index projection, never Field.
    helpers = {
        "fn index_value(fr: &Frame, l: LocalId) -> X<usize> {": """
            match Self::slot_value(fr,l)? {
                Value::Int(i,_) => usize::try_from(*i).or_else(|_|internal("negative checked index")),
                _ => internal("a checked index is not an integer"),
            }
        """,
        "fn read_place(fr: &Frame, pl: &Place) -> X<Value> {": """
            let mut v=Self::slot_value(fr,pl.local)?;
            for pr in &pl.proj { v=match (pr,v) {
                (Proj::Field(i),Value::Struct(_,fs)) => match fs.get(*i as usize) {
                    Some(x)=>x, None=>return internal("no such field"),
                },
                (Proj::Index(l),Value::Array(xs)) => {
                    let i=Self::index_value(fr,*l)?;
                    match xs.get(i) { Some(x)=>x, None=>return internal("a checked index is out of range"), }
                }
                _ => return internal("a projection does not fit the value"),
            }; }
            Ok(v.clone())
        """,
        "fn write_place(fr: &mut Frame, pl: &Place, new: Value) -> X<()> {": """
            let mut idx=Vec::with_capacity(pl.proj.len());
            for pr in &pl.proj { idx.push(match pr {
                Proj::Index(l)=>Some(Self::index_value(fr,*l)?), Proj::Field(_)=>None,
            }); }
            let Some(slot)=fr.slots.get_mut(pl.local.index()) else { return internal("no such local") };
            if pl.proj.is_empty() { *slot=Slot::Val(new); return Ok(()); }
            let Slot::Val(root)=slot else { return internal("store into an uninitialized root") };
            let mut v:&mut Value=root;
            for (pr,ix) in pl.proj.iter().zip(idx) { v=match (pr,v,ix) {
                (Proj::Field(i),Value::Struct(_,fs),_)=>match fs.get_mut(*i as usize) {
                    Some(x)=>x, None=>return internal("no such field"),
                },
                (Proj::Index(_),Value::Array(xs),Some(i))=>match xs.get_mut(i) {
                    Some(x)=>x, None=>return internal("a checked index is out of range"),
                },
                _=>return internal("a projection does not fit the value"),
            }; }
            *v=new; Ok(())
        """,
        "fn array_len(fr: &Frame, pl: &Place) -> X<usize> {": """
            match Self::read_place(fr,pl)? {
                Value::Array(xs)=>Ok(xs.len()), _=>internal("length of a non-array"),
            }
        """,
    }
    helpers["fn operand(&mut self, fr: &mut Frame, o: &Operand) -> X<Value> {"] = """
        match o {
            Operand::Copy(l)=>Self::slot_value(fr,*l).cloned(),
            Operand::Move(l)=>{let v=Self::slot_value(fr,*l)?.clone();fr.slots[l.index()]=Slot::Uninit;Ok(v)}
            Operand::Const(c)=>match c {
                ConstVal::Unit=>Ok(Value::Unit),ConstVal::Bool(b)=>Ok(Value::Bool(*b)),
                ConstVal::Int{..}=>match c.as_int(){Some((v,t))=>Ok(Value::Int(v,t)),None=>internal("bad integer constant"),},
                ConstVal::Bytes(_)=>internal("a byte string as an ordinary operand"),
            },
        }
    """
    helpers[
        "fn call_function(&mut self, fid: FnId, params: Vec<Slot>) -> X<(Value, Vec<Slot>)> {"
    ] = """
        let p=self.p;
        let Some(f)=p.fns.get(fid.index()) else {return internal("no such function")};
        let Some(body)=&f.body else {return internal(format!("{} has no body",f.name))};
        if self.depth>=self.limits.max_call_depth{return Err(Abort::Limit(ResourceLimit::CallDepth(self.limits.max_call_depth)));}
        self.depth+=1;
        let nparams=params.len();let mut slots=params.clone();slots.resize(f.locals.len(),Slot::Uninit);
        let mut fr=Frame{fid,f,slots,entry:params,entry_measure:None};
        let flow=self.block(&mut fr,body)?;self.depth-=1;
        match flow {Flow::Return(v)=>{fr.slots.truncate(nparams);Ok((v,fr.slots))}
        Flow::Normal=>internal(format!("{} completed without Return",f.name)),}
    """
    helpers["fn block(&mut self, fr: &mut Frame<'p>, b: &'p [Stmt]) -> X<Flow> {"] = """
        for s in b {self.tick()?; if let Flow::Return(v)=self.stmt(fr,s)? {return Ok(Flow::Return(v));}}
        Ok(Flow::Normal)
    """
    loop = re.sub(r"//[^\n]*", "", source)
    start = loop.index("    fn run_loop(")
    sig = loop[start : loop.index("-> X<Flow> {", start) + len("-> X<Flow> {")]
    method = block(loop, sig)
    # Kamotsu constructs the kernel interpreter with contract checking
    # disabled. Remove precisely the one contract-only conditional block.
    contracts = block(method, "if self.check {")
    unconditional = compact(method[len(sig) : -1].replace(contracts, ""))
    expected_loop = """
        let item=fr.f.name.clone();let site=CheckLoc::Site(s.site);let mut first=true;
        let mut previous: Option<Result<Vec<BigInt>,Stop>>=None;
        loop {first=false;self.tick()?;
        if let Flow::Return(v)=self.block(fr,head)? {return Ok(Flow::Return(v));}
        match self.operand(fr,cond)? {
          Value::Bool(false)=>return Ok(Flow::Normal),Value::Bool(true)=>{}
          _=>return internal("a loop condition is not a bool"),
        }
        if let Flow::Return(v)=self.block(fr,body)? {return Ok(Flow::Return(v));}
        }
    """
    if unconditional != compact(expected_loop):
        raise ValueError("unsupported kernel loop scheduling")
    if compact("""
       StmtKind::If{cond,then_block,else_block}=>match self.operand(fr,cond)?{
         Value::Bool(true)=>self.block(fr,then_block),Value::Bool(false)=>self.block(fr,else_block),
         _=>internal("a condition is not a bool"),
       },
    """) not in compact(source):
        raise ValueError("unsupported conditional block dispatch")
    helpers["StmtKind::Return { value } => {"] = """
        let v=match value {Some(o)=>self.operand(fr,o)?,None=>Value::Unit,};
        if self.check {self.check_return(fr,s,&v);} Ok(Flow::Return(v))
    """
    # Only these modes occur in the four audited functions. The live typed
    # proof checks the exact parameter list and excludes ghosts or intrinsics.
    call = compact(
        block(
            source,
            "fn call(&mut self, fr: &mut Frame<'p>, s: &Stmt, dst: Option<LocalId>, callee: &Callee, args: &[Arg], ghost_args: &[Spec]) -> X<()> {",
        )
    )
    phases = [
        "for(k,prm)intarget.params.iter().enumerate(){",
        (
            "Some(Arg::Value(o))=>Slot::Val(self.operand(fr,o)?),"
            "Some(Arg::Shared(pl))=>Slot::Val(Self::read_place(fr,pl)?),"
            "Some(Arg::Mut(pl))=>{writeback.push((k,pl));Slot::Val(Self::read_place(fr,pl)?)}"
            'None=>returninternal("missingargument"),},};params.push(slot);}'
        ),
        (
            "letresult=self.call_function(*fid,params);self.workspace_bytes=initial_workspace;let(v,finals)=result?;"
            "for(k,pl)inwriteback{matchfinals.get(k){Some(Slot::Val(x))=>Self::write_place(fr,pl,x.clone())?,"
            '_=>returninternal("a&mutreferenthasnovalueatreturn"),}}'
            "ifletSome(d)=dst{fr.slots[d.index()]=Slot::Val(v);}Ok(())}"
        ),
    ]
    cursor = 0
    for phase in phases:
        if call.count(phase) != 1 or call.find(phase, cursor) < 0:
            raise ValueError("unsupported parameter-copy or result-restoration phase")
        cursor = call.index(phase, cursor) + len(phase)
    helpers["StmtKind::While { head, cond, invariants, decreases, body } => {"] = """
        self.run_loop(fr,s,head,cond,invariants,decreases,body)
    """
    helpers["StmtKind::Call { dst, callee, args, ghost_args } => {"] = """
        self.call(fr,s,*dst,callee,args,ghost_args)?;Ok(Flow::Normal)
    """
    for signature, body in helpers.items():
        if compact(block(source, signature)) != compact(signature + body + "}"):
            raise ValueError(f"unsupported frame primitive {signature}")
    lower = {"<": "<", "<=": "≤"}[bound[1]]
    upper = {">=": "≥", ">": ">"}[bound[2]]
    stored = {"i": "i.toNat", "lenasi128": "n"}[bound[3]]
    tag = {"Usize": ".size", "U64": ".word"}[bound[4]]
    return f"if i {lower} 0 ∨ i {upper} (n : Int) then none else some (.number {tag} {stored})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source = (ROOT / "crates/makoto-interp/src/exec.rs").read_text()
    constants = (ROOT / "crates/makoto-core/src/exec.rs").read_text()
    as_int = "pub fn as_int(&self) -> Option<(i128, IntTy)> {"
    expected = "match self {ConstVal::Int {value,ty}=>value.parse().ok().map(|v|(v,*ty)),_=>None,}}"
    if compact(block(constants, as_int)) != compact(as_int + expected):
        raise ValueError("unsupported source integer constant decoder")
    actual = translated(source)
    mutated = translated(source.replace("i < 0 || i >= len as i128", "i < 0 || i > len as i128"))
    if actual == mutated:
        raise ValueError("could not mutate bounds comparison")
    text = """-- Generated from the production interpreter by runtime_frames.py.
import audit.NativeProof.TypeErasure

namespace NativeProof.RuntimeFrame
open TypeErasure

abbrev Slots := Array (Option Value)

def read (s : Slots) (i : Nat) : Option Value := (s[i]?).join

/-- Successful plain local writes. The caller establishes an in-range
destination as in the validated production body. -/
def put (s : Slots) (d : Nat) (v : Value) : Option Slots :=
  if d < s.size then some (s.setIfInBounds d (some v)) else none

/-- Unprojected or singly-indexed load. A production checked index is a
nonnegative host usize, and each kernel array element has type u64. -/
def atPlace (s : Slots) (p : CoreExec.Place) : Option Value := do
  let root ← read s p.var
  match p.index with
  | none => return root
  | some idx =>
    let .number _ i ← read s idx | none
    let .words xs := root | none
    return .number .word (← xs[i]?)

/-- The projected index is read from the old frame. A failed lookup
performs no prior store in the kernel's one-projection fragment. -/
def writeAt (s : Slots) (p : CoreExec.Place) (v : Value) : Option Slots := do
  match p.index with
  | none => put s p.var v
  | some idx =>
    let .number _ i ← read s idx | none
    let .words xs ← read s p.var | none
    guard (i < xs.length)
    let .number _ n := v | none
    put s p.var (.words (xs.set i n))

"""
    text += f"def boundsValue (i : Int) (n : Nat) : Option Value :=\n  {actual}\n\n"
    text += f"def wrongBounds (i : Int) (n : Nat) : Option Value :=\n  {mutated}\n\nend NativeProof.RuntimeFrame\n"
    path = HERE / "FrameSource.lean"
    if args.write:
        path.write_text(text)
    elif path.read_text() != text:
        raise SystemExit("Rust frame handling changed; regenerate and prove the frame semantics")
    print(
        "Matched Rust slot, single-index place and statement rules, plus the off-by-one mutation."
    )


if __name__ == "__main__":
    main()
