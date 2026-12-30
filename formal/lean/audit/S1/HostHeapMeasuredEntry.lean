import HostHeapMeasuredScan

/-! The scan is independent of observed lengths and all oracle replies.
    Every successful return accounts for the exact initial stock and
    for consumption by grants. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def verify (bytes : List UInt8) (fid : Nat) (ids : List Nat)
    (patience depth : Nat) : Option (Schema.Program × Func) := do
  let p ← Raw.decodeAll bytes
  guard (Bridge.declarations p && GateRaw.Drive.bodyless p)
  let f ← p.fns[fid]?
  guard (fid ∈ ids ∧ check p ids patience depth = true)
  return (p,f)

variable {bytes : List UInt8} {ids : List Nat} {patience depth fid : Nat}
    {obs : Obs} {p : Schema.Program} {f : Func}

theorem fromBytes (ok : verify bytes fid ids patience depth = some (p,f)) :
    Raw.decodeAll bytes = some p ∧ (∀ u, Raw.Represents bytes u ↔ u = p) ∧
    p.fns[fid]? = some f ∧
    ∀ q : VC.Input, q.fid = fid → Residue.inputs p f q.args = true → 0 < q.budget.depth →
      VC.conditions p q obs true post := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p',read,_,⟨decl,hosts⟩,f',index,_,⟨mem,pass⟩,rfl,rfl⟩ := ok
  refine ⟨read,Raw.uniqueAt read,index,?_⟩
  intro q same good positive
  subst fid
  simp only [Residue.inputs,Bool.and_eq_true,decide_eq_true_eq,Static.zipAll] at good
  obtain ⟨⟨⟨⟨count,_,distinct⟩,typed⟩,live⟩,names⟩ := good
  have args : Static.Admissible p' f' q.args :=
    ⟨count,typed,List.all_eq_true.mp live,distinct⟩
  exact Borrow.anyDepth index (issued obs pass q.fuel mem index) args names decl hosts positive

theorem entry {req : HostBox.Request obs}
    (ok : verify bytes req.fid ids patience depth = some (p,f))
    (args : Residue.inputs p f req.args = true) :
    match HostReserve.entry bytes req with
    | .rejected why _ _ => why = .limit
    | .success out =>
      ∃ c t, Raw.beginAt machine p req.fid = some c ∧ Calls.prepare p f req.args = some t ∧
        Raw.Full.Correct machine (HostReserve.engine obs req.oracle) p f req.budget c
          (HostBox.start req f t) out ∧ Static.Has p false f.ret out.value ∧
        req.next ≤ out.memory.next ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
        ∃ issued, (HostBox.start req f t).stock = issued ++ out.memory.stock ∧
          issued.length + out.memory.stock.length = req.fuel ∧
          BoxOracle.grants req.oracle out.memory.next =
            BoxOracle.grants req.oracle req.next + issued.length ∧
          (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
            (Calls.seen (Calls.viewsOf f) 0 req.args ++ issued) := by
  obtain ⟨read,_,index,safe⟩ := fromBytes (obs := obs) ok
  simp only [HostReserve.entry,read]
  by_cases zero : req.budget.depth = 0
  · simp [HostReserve.enter,zero]
  let x : VC.Input := ⟨req.fid,req.args,req.budget,req.fuel,req.next,req.world,req.input⟩
  obtain ⟨_,g,c,t,slot,init,prep,run⟩ :=
    VC.functionIff.mp (safe x rfl args (Nat.pos_of_ne_zero zero))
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
    obtain ⟨steps,ty,next,unique,names,stock,count,owners⟩ := result
    refine ⟨c,t,init,prep,steps,ty,next,unique,names,stock,?_,count,owners⟩
    have len := congrArg List.length stock
    simpa [VC.boot,x] using len.symm

#print axioms fromBytes
#print axioms entry
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
