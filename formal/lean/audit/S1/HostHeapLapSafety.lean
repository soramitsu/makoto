import HostHeapLapProgress
import HostHeapDepthEntry

/-! The final static check does not ask for an execution bound.
    Transfer to a shallower stack with the bodyless-intrinsic checks
    of the existing mixed engine. Both oracle and tape are arbitrary. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {input : VC.Input}
    {bytes : List UInt8} {l : Raw.Loop} {a : Plan} {depth patience fid : Nat}

theorem generated (read : Raw.decodeAll bytes = some p) (index : p.fns[input.fid]? = some f)
    (ok : check p f depth patience = some (l,a)) (args : Static.Admissible p f input.args)
    (cap : 1 + a.depth ≤ input.budget.depth) :
    VC.conditions p input obs true post := by
  obtain ⟨decl,_,_,_,flag,src,arg,site,loc,body,_⟩ := checked ok
  let code := [instruction l flag src,⟨.Return arg,site,loc⟩]
  let c : Config Window := ⟨Raw.start machine input.fid code,[],0⟩
  have init : Raw.beginAt machine p input.fid = some c := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  have prep := StaticFlow.initialized decl args
  refine ⟨by omega,f,c,_,index,init,prep,VC.every.mpr ?_⟩
  intro oracle tape
  exact progress (req := VC.actual input oracle tape) read index ok args cap init prep

theorem anyDepth (read : Raw.decodeAll bytes = some p) (index : p.fns[input.fid]? = some f)
    (ok : check p f depth patience = some (l,a)) (args : Static.Admissible p f input.args)
    (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (pos : 0 < input.budget.depth) :
    VC.conditions p input obs true post := by
  let d := max input.budget.depth (1+a.depth)
  have stable : ∀ g, VC.Depth.respects (post p g) := fun _ _ _ _ _ => Iff.rfl
  apply (VC.Depth.entry (obs := obs) (a := input) (d := d) decl hosts stable pos
    (Nat.le_max_left _ _)).2
  exact generated (input := VC.Depth.atDepth input d) read index ok args (Nat.le_max_right _ _)

def verify (bytes : List UInt8) (fid depth patience : Nat) :
    Option (Schema.Program × Func × Raw.Loop × Plan) := do
  let p ← Raw.decodeAll bytes
  guard (Bridge.declarations p && GateRaw.Drive.bodyless p)
  let f ← p.fns[fid]?
  let (l,a) ← check p f depth patience
  return (p,f,l,a)

theorem certified (ok : verify bytes fid depth patience = some (p,f,l,a)) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ p.fns[fid]? = some f ∧
    ∀ input : VC.Input, input.fid = fid → Static.Admissible p f input.args →
      0 < input.budget.depth → VC.satisfies p input obs true post := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,⟨decl,hosts⟩,_,index,_,_,pass,rfl,rfl,rfl,rfl⟩ := ok
  refine ⟨Raw.uniqueAt read,index,?_⟩
  intro req eq args positive
  subst fid
  exact VC.functionIff.mp (anyDepth read index pass args decl hosts positive)

theorem entry {req : HostBox.Request obs}
    (ok : verify bytes req.fid depth patience = some (p,f,l,a))
    (args : Static.Admissible p f req.args) :
    match HostReserve.entry bytes req with
    | .rejected why _ _ => why = .limit
    | .success out =>
      (∃ c t, Raw.beginAt machine p req.fid = some c ∧ Calls.prepare p f req.args = some t ∧
        Raw.Full.Correct machine (HostReserve.engine obs req.oracle) p f req.budget c
          (HostBox.start req f t) out) ∧ Static.Has p false f.ret out.value ∧
      req.next ≤ out.memory.next ∧
      (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
      ∃ issued, BoxOracle.grants req.oracle out.memory.next =
          BoxOracle.grants req.oracle req.next + issued.length ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 req.args ++ issued) := by
  obtain ⟨_,index,safe⟩ := certified (obs := obs) ok
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨q,read,_,_,_,_,_,_,_,eq,_⟩ := ok
  subst q
  simp only [HostReserve.entry,read]
  by_cases zero : req.budget.depth = 0
  · simp [HostReserve.enter,zero]
  let x : VC.Input := ⟨req.fid,req.args,req.budget,req.fuel,req.next,req.world,req.input⟩
  obtain ⟨_,g,c,t,slot,init,prep,run⟩ := safe x rfl args (Nat.pos_of_ne_zero zero)
  cases Option.some.inj (index.symm.trans slot)
  have result := run req.oracle req.tape
  have same : VC.actual x req.oracle req.tape = req := rfl
  simp only [same] at result
  cases outcome : HostReserve.enter p req with
  | rejected why site ticks =>
    rw [outcome] at result
    exact result.1
  | success out =>
    rw [outcome] at result
    obtain ⟨correct,typed,number,unique,issued,_,count,owned⟩ := result
    exact ⟨⟨c,t,init,prep,correct⟩,typed,number,unique,issued,count,owned⟩

#print axioms generated
#print axioms anyDepth
#print axioms certified
#print axioms entry
end Makoto.S1.HostReserve.StaticBox.Lap
