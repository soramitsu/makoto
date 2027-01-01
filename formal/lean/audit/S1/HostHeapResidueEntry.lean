import HostHeapResidueScan

/-! Decode the original bytes and check both the call table and
    external values. Neither a runtime index bound nor a trusted
    fact about the input owner identities is required. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def inputs (p : Schema.Program) (f : Func) (args : List Full.Value) : Bool :=
  decide (args.length = f.params.length ∧ args.length ≤ f.locals.length ∧
    (args.flatMap Full.Value.owners).Nodup) &&
  (args.zip f.locals).all (fun x => fits p false 64 x.2.ty x.1) &&
  args.all Full.Value.live && args.all (Full.Value.every label)

def verify (bytes : List UInt8) (fid : Nat) (args : List Full.Value)
    (ids : List Nat) (patience depth : Nat) : Option (Schema.Program × Func) := do
  let p ← Raw.decodeAll bytes
  guard (Bridge.declarations p && GateRaw.Drive.bodyless p)
  let f ← p.fns[fid]?
  guard (fid ∈ ids ∧ check p ids patience depth = true)
  guard (inputs p f args)
  return (p,f)

variable {bytes : List UInt8} {ids : List Nat} {patience depth : Nat}
    {obs : Obs} {p : Schema.Program} {f : Func} {q : VC.Input}

theorem fromBytes (ok : verify bytes q.fid q.args ids patience depth = some (p,f)) :
    Raw.decodeAll bytes = some p ∧ (∀ u, Raw.Represents bytes u ↔ u = p) ∧ p.fns[q.fid]? = some f ∧
    (0 < q.budget.depth → VC.satisfies p q obs true post) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p',read,_,⟨decl,hosts⟩,f',index,_,⟨mem,pass⟩,_,good,rfl,rfl⟩ := ok
  simp only [inputs,Bool.and_eq_true,decide_eq_true_eq,Static.zipAll] at good
  obtain ⟨⟨⟨⟨count,_,distinct⟩,typed⟩,live⟩,names⟩ := good
  have args : Static.Admissible p' f' q.args :=
    ⟨count,typed,List.all_eq_true.mp live,distinct⟩
  refine ⟨read,Raw.uniqueAt read,index,fun positive => ?_⟩
  exact VC.functionIff.mp (Borrow.anyDepth index (issued obs pass q.fuel mem index)
    args names decl hosts positive)

theorem entry {req : HostBox.Request obs}
    (ok : verify bytes req.fid req.args ids patience depth = some (p,f)) :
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
  let x : VC.Input := ⟨req.fid,req.args,req.budget,req.fuel,req.next,req.world,req.input⟩
  obtain ⟨read,_,index,safe⟩ := fromBytes (q := x) (obs := obs) ok
  simp only [HostReserve.entry,read]
  by_cases zero : req.budget.depth = 0
  · simp [HostReserve.enter,zero]
  obtain ⟨_,g,c,t,slot,init,prep,run⟩ := safe (Nat.pos_of_ne_zero zero)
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

#print axioms fromBytes
#print axioms entry
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
