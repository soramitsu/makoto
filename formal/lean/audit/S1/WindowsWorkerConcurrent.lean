import WindowsWorkerOutcomes
import WindowsWorkerInspect

/-! The registry may contain intervening operations on other workers.
    Couple this history to the checked invocation by its issued name
    and its worker return. The cooperative replay keeps its own order. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

abbrev Changes := List (Lifecycle.Windows.Change Raw.Full.Value)

def verifyInterleaved (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (args : List Raw.Full.Value) (input : Calls.Oracle) (sizes : Sizes) (deniedFuel : Nat)
    (past xs : Changes) :
    Option (Schema.Program × Nat × JoinResults × Declined.Receipt Raw.Window ×
      Links.State Raw.Full.Value × Links.State Raw.Full.Value) := do
  let (p,i,result,r) ← verifyOutcomes bs depth b args input sizes deniedFuel
  let s ← Links.check Links.start past
  guard ((Numbering.decode past).next = 2)
  let t ← Links.checkJoin s 1 result.worker.value xs
  return (p,i,result,r,s,t)

variable {p : Schema.Program} {b : Raw.Budget} {input : Calls.Oracle} {bs : List UInt8}
    {entry depth deniedFuel : Nat} {sizes : Sizes} {result : JoinResults}
    {args : List Raw.Full.Value} {r : Declined.Receipt Raw.Window}
    {past xs : Changes} {s t : Links.State Raw.Full.Value}

def Accepted (past xs : Changes) (s t : Links.State Raw.Full.Value) (v : Raw.Full.Value) :=
  let k := s.last + 1
  Links.Trace Links.start past s ∧ (Numbering.decode past).next = 2 ∧ k < 2^64 ∧ k ≠ 1 ∧
    Links.JoinOrder 1 v (xs.flatMap (actions k)) ∧
    Links.Trace (Links.rollback s 1) (xs.flatMap (apart k)) t

theorem interleavedIff :
    verifyInterleaved bs depth b args input sizes deniedFuel past xs =
      some (p,entry,result,r,s,t) ↔
    verifyOutcomes bs depth b args input sizes deniedFuel = some (p,entry,result,r) ∧
      Accepted past xs s t result.worker.value := by
  simp only [verifyInterleaved,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq,Links.checked]
  constructor
  · rintro ⟨p,i,pair,r,invoked,s,path,_,count,t,checked,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨invoked,path,count,(Links.checkedJoin (Links.reachable path).1).mp checked⟩
  · rintro ⟨invoked,path,count,good⟩
    exact ⟨_,_,_,_,invoked,_,path,(),count,_,
      (Links.checkedJoin (Links.reachable path).1).mpr good,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem appendTrace {u : Links.State Raw.Full.Value}
    (first : Links.Trace u past s) (second : Links.Trace s xs t) :
    Links.Trace u (past ++ xs) t := by
  induction first with
  | nil => exact second
  | cons go _ ih => exact .cons go (ih second)

theorem windowsInterleaved [Goal.Meaning]
    (ok : verifyInterleaved bs depth b args input sizes deniedFuel past xs =
      some (p,entry,result,r,s,t)) :
    let k := (Numbering.decode past).key 2
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    p.fns[entry]? = some r.caller ∧ r.caller.ensures ≠ [] ∧
    (∀ seed code, Alternatives p entry b sizes seed code result r) ∧
    Goal.Promises p r.caller args result.parent.memory.live.store result.parent.value ∧
    Goal.Promises p r.caller args r.out.memory.live.store r.out.value ∧
    k = s.last+1 ∧ Links.Trace Links.start (past ++ .spawn 1 :: xs) t ∧ Links.Valid t ∧
    Links.JoinOrder 1 result.worker.value (xs.flatMap (actions k)) ∧
    Links.find k t.rows = none ∧
    ∀ tail z, Links.Trace t tail z → Links.find k z.rows = none ∧
      tail.flatMap (actions k) = [] := by
  obtain ⟨verified,path,count,good⟩ := interleavedIff.mp ok
  obtain ⟨unique,root,hit,clauses,runs,yes,no⟩ := windowsOutcomes verified
  have key := Numbering.nextId (Numbering.aligned path)
  rw [count] at key
  have hs := (Links.reachable path).1
  obtain ⟨trace,valid,empty,rest⟩ := Links.finalCopy hs ((Links.checkedJoin hs).mpr good)
  dsimp only
  rw [key]
  exact ⟨unique,root,hit,clauses,runs,yes,no,rfl,appendTrace path trace,valid,good.2.2.1,empty,rest⟩

#print axioms interleavedIff
#print axioms windowsInterleaved
end Makoto.S1.Cooperative.Network.Typed.Fork
