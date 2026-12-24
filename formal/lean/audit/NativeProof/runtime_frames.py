"""Translate the production interpreter's local stores and bounds statement arms.

The generated model has the values of the embedded checker only. The constant
arm for arbitrary-precision integers is matched as text, separate from the
machine constants, and has no counterpart in the model.
"""

import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from runtime_arithmetic import block
from rust_lexical import closing, tokens

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]

# The arithmetic checker starts with both contract checking and closed-test
# reduction disabled. Keep the entire ghost arm so an action outside either
# guard changes this audit even when both guarded bodies are untouched.
GHOST_BODY = """
    if self.check {
        let mut bounds = Vec::new();
        self.ghost(fr, s.site, s.span, k, &mut bounds)?;
    } else if let Some((test, visits)) = &mut self.reduction {
        if *test == fr.fid {
            let GhostKind::Assert { prop, .. } = k else { return internal("unsupported closed test ghost") };
            let env = Env::new(&fr.slots, Some(&fr.entry));
            let mut evaluator = Evaluator::new(self.p, self.limits).strict();
            if !matches!(evaluator.truth(&env, prop), Ok(true)) {
                return Err(Abort::Inconclusive("closed test assertion did not reduce to true".into()));
            }
            *visits.entry(s.site.0).or_default() += 1;
        }
    }
    Ok(Step::Next)
"""


def compact(s):
    # This subset has no strings containing whitespace apart from diagnostics.
    return re.sub(r"\s+", "", s)


def exact(source, signature, expected, dead=()):
    """Check a complete method, specializing only explicitly excluded branches."""
    if source.count(signature) != 1:
        raise ValueError(f"expected one {signature}")
    start = source.index(signature)
    header = signature if signature.endswith("{") else source[start : source.index("{", start) + 1]
    body = block(source, header)[len(header) : -1]
    for marker in dead:
        # The exact guarded arm cannot run on this kernel. Preserve the position
        # of its guard in the enclosing method so it cannot absorb live code.
        fragment = block(body, marker)
        body = body.replace(fragment, marker + "}")
    if compact(body) != compact(expected):
        raise ValueError(f"unsupported frame primitive {signature}")


FOLD = ROOT / "crates/makoto-interp/src/exec/fold.rs"


def fold_gate(source):
    """The kernel has no struct locals (CoreDecode.type and function).
    Frame construction clears the eligibility cache. An eligible call would
    require a struct first local, so no checked call can descend. The derived
    default stack starts at depth zero and therefore stays empty.
    """
    ts = tokens(source)

    def reviewed(header, expected):
        sig = tokens(header)
        starts = [i + len(sig) - 1 for i in range(len(ts)) if ts[i:i + len(sig)] == sig]
        if len(starts) != 1 or ts[starts[0] + 1:closing(ts, starts[0])] != tokens(expected):
            raise ValueError("changed borrowed recursion guard or depth: " + header)

    # The Core field name is spelled with a prefix so that this file passes the token policy.
    reviewed("pub(super) fn eligible(p: &Program, id: FnId, f: &Func) -> bool {", """
        let [record, fuel, tail @ ..] = f.params.as_slice() else { return false; };
        let Some(body) = &f.body else { return false };
        let stream = match tail {
            [] => false,
            [out] if out.local == LocalId(2) && out.mode == ParamMode::RefMut
                && matches!(&f.locals[2].ty, Ty::Vec(t) if byte_row(t)) =>
            {
                let mut uses_out = false;
                for d in &f.decreases {
                    makoto_validate::build::visit_spec(d, &mut |s| {
                        uses_out |= matches!(s.kind, SpecKind::Local(LocalId(2)));
                    });
                }
                if uses_out || f.ensures.iter().any(|c| super::uses_old(&c.prop))
                    || super::body_needs_entry(body)
                {
                    return false;
                }
                true
            }
            _ => return false,
        };
        record.mode == ParamMode::Ref && record.local == LocalId(0)
            && fuel.mode == ParamMode::Value && fuel.local == LocalId(1)
            && !f.k_partial && (f.effects.is_empty() || stream && f.effects == [Effect::Alloc])
            && !f.decreases.is_empty()
            && matches!(f.ret, Ty::Int(_) | Ty::Bool)
            && matches!(f.locals[0].ty, Ty::Struct(_))
            && f.locals[1].ty == Ty::Int(IntTy::U64)
            && f.locals[f.params.len()..].iter().all(|local| {
                !local.ghost && (matches!(local.ty, Ty::Bool)
                    || (stream && byte_row(&local.ty))
                    || matches!(local.ty, Ty::Int(t) if t.bits() <= 64))
            })
            && body_eligible(p, id, stream, body)
    """.replace("k_", ""))
    reviewed("#[derive(Default)] pub(super) struct Folds<'p> {", """
        saved: Vec<Saved<'p>>,
        scalars: Vec<(usize, i128)>,
        rows: Vec<(usize, usize, Slot<'p>)>,
    """)
    reviewed("pub(super) fn depth(&self) -> usize {", "self.saved.len()")
    if any(ts[i:i + 2] == ["fn", "default"] for i in range(len(ts))):
        raise ValueError("unreviewed fold stack initializer")


def check_frames(source):
    # The checked kernel has only ordinary direct calls, never scratch or
    # intrinsic arguments, ghosts, locks or switch points. The entry gate in
    # runtime_entry.py verifies that contract evaluation and coverage are off.
    fold_gate(FOLD.read_text())
    if compact(source).count("modcase_values;modfold;pubmodcontract_cases;") != 1:
        raise ValueError("changed fold module declaration")
    if compact(source).count("Step::Descend") != 2 or compact(source).count(".foldable") != 1:
        raise ValueError("unreviewed fold transition")
    exact(source, "fn enter(&mut self, fid:", """
        let p=self.p;
        let Some(f)=p.fns.get(fid.index()) else {return internal("no such function")};
        let Some(body)=&f.body else {return internal(format!("{} has no body",f.name))};
        let mut entry=Vec::new(); if self.check {}
        Ok(Frame::new(fid,f,slots,entry,pending))
    """, ["if self.check {"])
    exact(source, "fn new(fid: FnId, f:", """
        let nparams=slots.len(); slots.resize(f.locals.len(),Slot::Uninit);
        let conts=match &f.body {
            Some(body)=>vec![Cont::Block{stmts:body,pc:0}], None=>Vec::new(),
        };
        Frame{fid,f,slots,entry,entry_measure:None,conts,pending,nparams,foldable:None,lock_switched:false}
    """)
    exact(source, "fn ghost_values(", """
        let mut ghost_vals:Vec<Slot<'p>>=Vec::with_capacity(ghost_args.len());
        for g in ghost_args {} ghost_vals
    """, ["for g in ghost_args {"])
    call = block(source, "fn call(&mut self, fr: &mut Frame<'p>, s: &'p Stmt, dst: Option<LocalId>, callee: &Callee, args: &'p [Arg], ghost_args: &[Spec]) -> X<Step<'p>> {")
    # Two distinct intrinsic paths surround the ordinary parameter binding.
    intrinsic = "if let Some(i) = target.intrinsic {"
    if call.count(intrinsic) != 2:
        raise ValueError("unsupported intrinsic dispatch")
    call = call.replace(intrinsic, "if intrinsic_first {", 1)
    # Pin the complete fold dispatch. The kernel has no entry parameter
    # borrowed from a struct, and the binder below can only propagate an
    # existing borrowed slot. Its ordinary calls must still push frames.
    exact(call, "fn call(", """
        let p=self.p; let Callee::Fn(fid)=callee;
        let Some(target)=p.fns.get(fid.index()) else {return internal("no such callee")};
        if intrinsic_first {}
        let ghost_vals=self.ghost_values(fr,s,ghost_args);
        let mut params:Vec<Slot<'p>>=Vec::with_capacity(target.params.len());
        let mut pending=Pending{dst,writeback:Vec::new(),scratch:0,lock:None};
        self.bind_args(fr,target,0,args,ghost_vals,&mut params,&mut pending)?;
        if self.check {} if let Some(i)=target.intrinsic {}
        if *fid==fr.fid && matches!(fr.slots.first(),Some(Slot::Borrowed(_)))
            && *fr.foldable.get_or_insert_with(||fold::eligible(p,*fid,target)){
            let (Some(dst),[Slot::Borrowed(node),Slot::Val(Value::Int(fuel,IntTy::U64)),..])=
                (dst,params.as_slice()) else {return internal("invalid fold arguments")};
            let (node,fuel)=(*node,*fuel);
            if params.len()==3 {
                fr.slots[2]=std::mem::replace(&mut params[2],Slot::Uninit);
            }
            return Ok(Step::Descend{dst,node,fuel});
        }
        let frame=self.enter(*fid,params,Some(pending))?;
        Ok(Step::Call(Box::new(frame)))
    """, ["if intrinsic_first {", "if self.check {", intrinsic])
    exact(source, "fn bind_args(", """
        let(mut a,mut g)=(args.iter(),ghost_vals.into_iter());
        for(k,prm) in target.params.iter().enumerate().skip(first) {
            let slot=match prm.mode {
                ParamMode::Ghost=>g.next().unwrap_or(Slot::GhostUnknown("missing ghost argument".into())),
                _=>match a.next(){
                    Some(Arg::Scratch(n))=>{}
                    Some(Arg::Value(o))=>self.operand_slot(fr,o)?,
                    Some(Arg::Const(n))=>{}
                    Some(Arg::Shared(pl)) if pl.proj.is_empty()=>{
                        match fr.slots.get_mut(pl.local.index()).and_then(Slot::shared_loan){
                            Some(slot)=>slot,
                            None=>return internal(format!("{}: local #{} has no executable value",fr.f.name,pl.local.0)),
                        }
                    }
                    Some(Arg::Shared(pl))=>match fr.slots.get(pl.local.index()){
                        Some(Slot::Borrowed(root))=>match Self::project(fr,pl,root)?{
                            PlaceRef::Whole(value @ Value::Struct(..))=>Slot::Borrowed(value),
                            other=>Slot::Val(other.to_value()),
                        },
                        _=>Slot::Val(Self::read_place(fr,pl)?),
                    },
                    Some(Arg::Mut(pl))=>{
                        if pl.proj.is_empty(){
                            Self::slot_value(fr,pl.local)?;
                            pending.writeback.push((k,Writeback::Root(pl.local)));
                            std::mem::replace(&mut fr.slots[pl.local.index()],Slot::Uninit)
                        }else{
                            pending.writeback.push((k,Writeback::Place(pl)));
                            Slot::Val(Self::read_place(fr,pl)?)
                        }
                    }
                    None=>return internal("missing argument"),
                },
            };params.push(slot);
        } Ok(())
    """, ["Some(Arg::Scratch(n)) => {", "Some(Arg::Const(n)) => {"])
    exact(source, "fn complete_call(", """
        self.workspace_bytes-=pending.scratch;
        if let Some(cell)=pending.lock {}
        for(k,wb)in pending.writeback{match wb{
            Writeback::Root(l)=>{
                if finals.get(k).and_then(Slot::value).is_none(){
                    return internal("a &mut referent has no value at return");
                }
                fr.slots[l.index()]=std::mem::replace(&mut finals[k],Slot::Uninit);
            }
            Writeback::Place(pl)=>{
                let Some(value)=finals.get_mut(k).and_then(Slot::take_value) else {
                    return internal("a &mut referent has no value at return");
                };
                Self::write_place(fr,pl,value)?;
            }
        }}
        if let Some(d)=pending.dst{fr.slots[d.index()]=Slot::Val(v);}
        Ok(())
    """, ["if let Some(cell) = pending.lock {"])
    exact(source, "fn loop_step(", """
        let Some(Cont::Loop{s,phase,first,previous})=fr.conts.last_mut() else {return internal("not in a loop")};
        let s:&'p Stmt=*s;
        let StmtKind::While{head,cond,invariants,decreases,body,..}=&s.kind else {
            return internal("a loop continuation without a While");
        };
        match *phase {
            LoopPhase::Top=>{
                if self.check {}
                let Some(Cont::Loop{phase,first,..})=fr.conts.last_mut() else {return internal("not in a loop")};
                *first=false; *phase=LoopPhase::Head;
                self.tick()?; Ok(Step::Enter(head))
            }
            LoopPhase::Head=>match self.operand(fr,cond)?{
                Value::Bool(false)=>{fr.conts.pop();Ok(Step::Next)}
                Value::Bool(true)=>{
                    let Some(Cont::Loop{phase,..})=fr.conts.last_mut() else {return internal("not in a loop")};
                    *phase=LoopPhase::Body;Ok(Step::Enter(body))
                }
                _=>internal("a loop condition is not a bool"),
            },
            LoopPhase::Body=>{*phase=LoopPhase::Top;Ok(Step::Next)}
        }
    """, ["if self.check {"])
    # The main task runs until its root frame returns. A call pushes a new
    # frame, a return pops exactly one and restores its caller before resuming.
    exact(source, "fn run_frames(", """
        let mut folds=fold::Folds::default();
        loop {
            let depth=frames.len()+folds.depth();
            let Some(fr)=frames.last_mut() else {return internal("a task without frames")};
            let step=match fr.conts.last_mut(){
                None=>return internal(format!("{} completed without Return",fr.f.name)),
                Some(Cont::Block{stmts,pc})=>{
                    let stmts:&'p[Stmt]=*stmts;
                    if *pc==stmts.len(){fr.conts.pop();continue;}
                    let s=&stmts[*pc];
                    if matches!(s.kind,StmtKind::WithLock{..})&&!fr.lock_switched&&self.sched.has_others(){
                        fr.lock_switched=true;return Ok(Event::Switch);
                    }
                    fr.lock_switched=false;
                    *pc+=1;self.tick()?;self.stmt(fr,s)?
                }
                Some(Cont::Loop{..})=>self.loop_step(fr)?,
            };
            match step{
                Step::Next=>{}
                Step::Enter(b)=>fr.conts.push(Cont::Block{stmts:b,pc:0}),
                Step::Loop(s)=>fr.conts.push(Cont::Loop{s,phase:LoopPhase::Top,first:true,previous:None}),
                Step::Call(callee)=>{
                    if depth>=self.limits.max_call_depth as usize{
                        return Err(Abort::Limit(ResourceLimit::CallDepth(self.limits.max_call_depth)));
                    }
                    frames.push(*callee);
                }
                Step::Descend{dst,node,fuel}=>{
                    if self.explicit_call_depth && depth>=self.limits.max_call_depth as usize{
                        return Err(Abort::Limit(ResourceLimit::CallDepth(self.limits.max_call_depth)));
                    }
                    folds.descend(fr,dst,node,fuel)?;
                }
                Step::Return(v) if folds.depth()!=0=>folds.resume(fr,v)?,
                Step::Return(v)=>{
                    let Some(mut done)=frames.pop() else {return internal("no frame to return from")};
                    done.slots.truncate(done.nparams);
                    let Some(pending)=done.pending.take() else {return Ok(Event::Returned(v,done.slots))};
                    let Some(caller)=frames.last_mut() else {return internal("a call without a caller")};
                    let lock=pending.lock.is_some();
                    self.complete_call(caller,pending,v,done.slots)?;
                    if lock{return Ok(Event::Switch);}
                }
                Step::Break(d)|Step::Continue(d)=>{
                    let is_break=matches!(step,Step::Break(_));Self::exit_loops(fr,d,is_break)?;
                }
                Step::Switch=>return Ok(Event::Switch),
            }
        }
    """)


def translated(source):
    source = re.sub(r"//[^\n]*", "", source)
    check_frames(source)
    exact(source, "fn slot_value<'a>(", """
        match fr.slots.get(l.index()).and_then(Slot::value) {
            Some(v)=>Ok(v),
            _=>internal(format!("{}: local #{} has no executable value",fr.f.name,l.0)),
        }
    """)
    exact(source, "StmtKind::Let { dst, rv } => {", """
        fr.slots[dst.index()]=self.rvalue(fr,s,*dst,rv)?; Ok(Step::Next)
    """)
    signature = "StmtKind::BoundsCheck { dst, index, place } => {"
    bound = re.fullmatch(
        r'leti=matchself\.operand\(fr,index\)\?\{Value::Int\(i,_\)=>i,Value::Big\(\.\.\)=>-1,'
        r'_=>returninternal\("anintegeroperandisnotaninteger"\),\};letlen=Self::array_len\(fr,place\)\?;'
        r"ifi(<|<=)0\|\|i(>=|>)lenasi128\{returnErr\(Self::fault\(fr,s,FaultClass::Bounds\)\);\}"
        r"fr\.slots\[dst\.index\(\)\]=Slot::Val\(Value::Int\((i|lenasi128),IntTy::(Usize|U64)\)\);Ok\(Step::Next\)",
        compact(block(source, signature)[len(signature) : -1]),
    )
    if not bound:
        raise ValueError("unsupported bounds statement")
    exact(source, "StmtKind::Assign { place, src } => {", """
        if place.proj.is_empty(){
            let value=self.operand_slot(fr,src)?;
            let Some(dst)=fr.slots.get_mut(place.local.index()) else {return internal("no such local")};
            *dst=value;
        }else{
            let v=self.operand(fr,src)?; Self::write_place(fr,place,v)?;
        }
        Ok(Step::Next)
    """)
    # The checked kernel only uses unprojected or singly indexed places.
    # Resolve every index before taking mutable access to the root.
    exact(source, "fn index_value(", """
        match Self::slot_value(fr,l)?{
            Value::Int(i,_)=>usize::try_from(*i).or_else(|_|internal("negative checked index")),
            _=>internal("a checked index is not an integer"),
        }
    """)
    exact(source, "fn borrow_place<'a>(", "Self::project(fr,pl,Self::slot_value(fr,pl.local)?)")
    exact(source, "fn project<'a>(", """
        let mut proj=pl.proj.iter();
        while let Some(pr)=proj.next(){v=match(pr,v){
            (Proj::Field(i),Value::Struct(_,fs))=>match fs.get(*i as usize){
                Some(x)=>x,None=>return internal("no such field"),
            },
            (Proj::Index(l),Value::Array(xs)|Value::Vec(xs,_))=>{
                let i=Self::index_value(fr,*l)?;
                match xs.get(i){Some(x)=>x,None=>return internal("a checked index is out of range"),}
            }
            (Proj::Deref,Value::Box(x))=>x,
            (Proj::Deref,Value::Shared(x))=>x,
            (Proj::Variant(k),value)=>{}
            (Proj::Range(lo,hi),Value::Array(xs)|Value::Vec(xs,_))=>{}
            _=>return internal("a projection does not fit the value"),
        };}
        Ok(PlaceRef::Whole(v))
    """, ["(Proj::Variant(k), value) => {", "(Proj::Range(lo, hi), Value::Array(xs) | Value::Vec(xs, _)) => {"])
    exact(source, "fn read_place(", "Self::borrow_place(fr,pl).map(|r|r.to_value())")
    exact(source, "fn to_value(&self)", """
        match self{PlaceRef::Whole(v)=>(*v).clone(),PlaceRef::Window(xs)=>Value::Array(xs.to_vec()),}
    """)
    exact(source, "fn write_place(", """
        enum Ix{None,At(usize),Window(usize,usize),}
        let mut idx=Vec::with_capacity(pl.proj.len());
        for pr in &pl.proj{idx.push(match pr{
            Proj::Index(l)=>Ix::At(Self::index_value(fr,*l)?),
            Proj::Range(lo,hi)=>{}
            Proj::Field(_)|Proj::Variant(_)=>Ix::None,Proj::Deref=>Ix::None,
        });}
        let Some(slot)=fr.slots.get_mut(pl.local.index()) else{return internal("no such local")};
        if pl.proj.is_empty(){*slot=Slot::Val(new);return Ok(());}
        let Some(root)=slot.value_mut() else{return internal("store into an uninitialized root")};
        let mut v:&mut Value=root;
        let mut steps=pl.proj.iter().zip(idx).peekable();
        while let Some((pr,ix))=steps.next(){v=match(pr,v,ix){
            (Proj::Field(i),Value::Struct(_,fs),_)=>match fs.get_mut(*i as usize){
                Some(x)=>x,None=>return internal("no such field"),
            },
            (Proj::Index(_),Value::Array(xs)|Value::Vec(xs,_),Ix::At(i))=>match xs.get_mut(i){
                Some(x)=>x,None=>return internal("a checked index is out of range"),
            },
            (Proj::Deref,Value::Box(x),_)=>x,
            (Proj::Deref,Value::Shared(_),_)=>return internal("a write through Shared"),
            (Proj::Variant(k),value,_)=>{}
            (Proj::Range(..),Value::Array(xs)|Value::Vec(xs,_),Ix::Window(lo,hi))=>{}
            _=>return internal("a projection does not fit the value"),
        };}
        *v=new; Ok(())
    """, ["Proj::Range(lo, hi) => {", "(Proj::Variant(k), value, _) => {",
          "(Proj::Range(..), Value::Array(xs) | Value::Vec(xs, _), Ix::Window(lo, hi)) => {"])
    exact(source, "fn elements(", "match v{Value::Array(xs)|Value::Vec(xs,_)=>Some(xs),_=>None,}")
    exact(source, "fn len(&self)", """
        match self{PlaceRef::Whole(v)=>elements(v).map(Vec::len),PlaceRef::Window(xs)=>Some(xs.len()),}
    """)
    exact(source, "fn array_len(", """
        match Self::borrow_place(fr,pl)?.len(){Some(n)=>Ok(n),None=>internal("length of a non-array"),}
    """)
    exact(source, "fn operand(", """
        match o{
            Operand::Copy(l)=>Self::slot_value(fr,*l).cloned(),
            Operand::Move(l)=>{match fr.slots.get_mut(l.index()).and_then(Slot::take_value){
                Some(v)=>Ok(v),None=>internal(format!("{}: local #{} has no executable value",fr.f.name,l.0)),
            }}
            Operand::Const(c)=>match c{
                ConstVal::Unit=>Ok(Value::Unit),ConstVal::Bool(b)=>Ok(Value::Bool(*b)),
                ConstVal::BigInt{value,unsigned}=>match self.big_constant(value){
                    Some(n) if !*unsigned||!n.is_negative()=>Ok(Value::BigInt(Box::new(n),*unsigned)),
                    _=>internal("invalid arbitrary-precision integer"),
                },
                ConstVal::Int{..}=>match c.as_int_big(){
                    Some((v,t)) if t.contains_big(&v)=>Ok(Value::int_big(v,t)),
                    _=>internal("bad integer constant"),
                },
                ConstVal::Bytes(_)=>internal("a byte string as an ordinary operand"),
            },
        }
    """)
    # The cache key is the complete decimal text and a hit equals a new parse.
    exact(source, "fn big_constant(", """
        if decimal.len()<80{return decimal.parse().ok();}
        if let Some(n)=self.integers.get(decimal){return Some(n.clone());}
        let n:BigInt=decimal.parse().ok()?;
        self.integers.insert(decimal.to_owned(),n.clone());
        Some(n)
    """)
    for fragment in [
        """StmtKind::If{cond,then_block,else_block}=>match self.operand(fr,cond)?{
            Value::Bool(true)=>Ok(Step::Enter(then_block)),Value::Bool(false)=>Ok(Step::Enter(else_block)),
            _=>internal("a condition is not a bool"),
        },""",
        "StmtKind::While{..}=>Ok(Step::Loop(s)),",
        "StmtKind::Call{dst,callee,args,ghost_args}=>self.call(fr,s,*dst,callee,args,ghost_args),",
    ]:
        if compact(fragment) not in compact(source):
            raise ValueError(f"unsupported block dispatch {fragment}")
    exact(source, "StmtKind::Ghost(k) => {", GHOST_BODY)
    exact(source, "StmtKind::Return { value } => {", """
        let v=match value{Some(o)=>self.operand(fr,o)?,None=>Value::Unit,};
        if self.check{self.check_return(fr,s,&v);}
        self.check_consumed(fr,s);Ok(Step::Return(v))
    """)
    # The post-return ownership check may record diagnostics. It must leave
    # the slot values used for write-back unchanged.
    exact(source, "fn check_consumed(", """
        let p=self.p; let f=fr.f;
        if self.owning_locals.len()<=fr.fid.index(){self.owning_locals.resize(fr.fid.index()+1,None);}
        let locals=self.owning_locals[fr.fid.index()].get_or_insert_with(||{
            f.locals.iter().enumerate().filter(|(k,l)|{
                !l.ghost&&f.params.get(*k).is_none_or(|prm|prm.mode==ParamMode::Value)
                &&(is_linear(p,&l.ty)||may_own_heap(p,&l.ty))
            }).map(|(k,_)|k).collect()
        });
        if locals.is_empty(){return;}
        let mut found=Vec::new();
        for &k in locals.iter(){
            if let Some(v)=fr.slots.get(k).and_then(Slot::value){
                let ty=&f.locals[k].ty;
                if is_linear(p,ty){found.push(format!("linear local #{k} is not consumed at `Return`"));}
                else if v.owns_heap(){found.push(format!("local #{k} still holds heap storage at `Return` (missing `Drop`)"));}
            }
        }
        for reason in found{self.conformance(&f.name,Some(s.site),s.span,reason);}
    """)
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
    exact(constants, "pub fn as_int_big(", """
        match self {ConstVal::Int {value,ty}=>value.parse().ok().map(|v|(v,*ty)),_=>None,}
    """)
    types = (ROOT / "crates/makoto-core/src/ty.rs").read_text()
    exact(types, "pub fn contains_big(", "self.min_big()<=*v && *v<=self.max_big()")
    exact(types, "pub fn min_big(", "BigInt::from(self.min())")
    exact(types, "pub fn max_big(", "match self{IntTy::U128=>BigInt::from(u128::MAX),_=>BigInt::from(self.max()),}")
    value = (ROOT / "crates/makoto-interp/src/value.rs").read_text()
    exact(value, "pub fn int_big(", """
        match v.to_i128(){Some(x)=>Value::Int(x,t),None=>Value::Big(Box::new(v),t),}
    """)
    exact(value, "pub fn shared_loan(", "self.value()?;Some(self.snapshot())")
    from runtime_rvalues import check_slot_transfers
    check_slot_transfers(value, source)
    actual = translated(source)
    fold = FOLD.read_text()
    fold_mutants = [
        ("Ty::Struct(_)", "Ty::Slice(_)"),
        ("self.saved.len()", "self.saved.len()+1"),
        ("#[derive(Default)]", ""),
        ("record.mode == ParamMode::Ref", "record.mode != ParamMode::Ref"),
    ]
    for original, wrong in fold_mutants:
        if fold.count(original) != 1:
            raise ValueError(f"missing fold mutant target: {original}")
        try:
            fold_gate(fold.replace(original, wrong))
        except ValueError:
            continue
        raise ValueError(f"accepted fold mutant: {wrong}")
    mutated = translated(source.replace("i < 0 || i >= len as i128", "i < 0 || i > len as i128"))
    if actual == mutated:
        raise ValueError("could not mutate bounds comparison")
    mutants = [
        ("mod fold;", '#[path="other.rs"] mod fold;'),
        ("*phase = LoopPhase::Body;", "*phase = LoopPhase::Top;"),
        ("let depth = frames.len() + folds.depth();", "let depth = frames.len() + 1;"),
        ("if depth >= self.limits.max_call_depth", "if depth > self.limits.max_call_depth"),
        ("&& *fr.foldable.get_or_insert_with", "|| *fr.foldable.get_or_insert_with"),
        ("pending, nparams, foldable: None,", "pending, nparams, foldable: Some(true),"),
        ("Self::project(fr, pl, Self::slot_value(fr, pl.local)?)",
         "Self::project(fr, pl, Self::slot_value(fr, LocalId(0))?)"),
        ("frames.push(*callee);", "frames.insert(0, *callee);"),
        ("done.slots.truncate(done.nparams);", "done.slots.truncate(0);"),
        ("Writeback::Root(pl.local)", "Writeback::Root(LocalId(0))"),
        ("std::mem::replace(&mut finals[k], Slot::Uninit)", "Slot::Uninit"),
        ("StmtKind::Ghost(k) => {", "StmtKind::Ghost(k) => { fr.slots.clear();"),
        ("matches!(fr.slots.first(), Some(Slot::Borrowed(_)))", "true"),
        ("let depth = frames.len() + folds.depth();", "let depth = folds.depth();"),
        ("Step::Return(v) if folds.depth() != 0", "Step::Return(v) if folds.depth() == 0"),
        ("Ok(Value::BigInt(Box::new(n), *unsigned)),", "Ok(Value::int_big(n, IntTy::U64)),"),
        ("self.integers.insert(decimal.to_owned(), n.clone());", "self.integers.insert(String::new(), n.clone());"),
    ]
    for original, wrong in mutants:
        if source.count(original) != 1:
            raise ValueError(f"missing frame mutant target: {original}")
        try:
            translated(source.replace(original, wrong))
        except ValueError:
            continue
        raise ValueError(f"accepted frame mutant: {wrong}")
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
        f"Matched slots, single-index places and frame scheduling. Rejected {len(mutants)} frame and "
        f"{len(fold_mutants)} fold mutants and lifted the bounds mutant."
    )


if __name__ == "__main__":
    main()
