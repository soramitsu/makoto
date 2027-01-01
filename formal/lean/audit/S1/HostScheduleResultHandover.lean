import HostScheduleResultNotification
import HostLockReturn

/-! At the end of an actual prefix use the stack and lock invariants to
    retire the returning task, preserving the joiner and all cell contents. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

open Tasks.Selection.Terminal
variable {bytes : List UInt8} {fid depth : Nat} {j : Thread Unit V} [DecidableEq V]

def Handed (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (x z : System C V) (j : Thread Unit V) (v : V) (fid n : Nat) :=
  z.pool.stop = .live ∧ Notified z.pool x.pool.log j v ∧
  z.stack x.pool.current.id = none ∧ z.stack j.status.id = x.stack j.status.id ∧
  (z.stack j.status.id).isSome = true ∧
  z.pool.cells = x.pool.cells ∧ (∀ i, z.pool.cells i ≠ some none) ∧
    ∃ entry ds u, Raw.beginAt cur p fid = some entry ∧ ds.length = 2 * (n+1) ∧
      Replay (model cur p b) (Tasks.initial 0 ⟨entry,none⟩) ds (.running u) ∧
      Accurate z u ∧ Recorded u x.pool.current.id v

theorem handover (ok : check bytes depth fid = some p) (seed : Seed) (xs : List (Answer V))
    (arrived : run cur p b c (initial cur p fid seed) xs = x)
    (now : x.pool.stop = .live) (seen : x.stack x.pool.current.id = some y)
    (worker : x.pool.current.id ≠ 1)
    (found : waitingFor x.pool = some j) (openTask : j.status.result = none)
    (done : (event cur p b x.pool a y).status = .returned) :
    Handed cur p b x (tick cur p b c x a) j a.value fid xs.length := by
  obtain ⟨clear,_,cells,free,_,gone,saved⟩ := LockStack.retires ok seed xs arrived now seen done
  have ready : Ready cur p x := by
    rw [← arrived]
    exact Registry.ready ok seed xs (arrived.symm ▸ now)
  have mem : j ∈ x.pool.rest := List.mem_of_find?_eq_some found
  obtain ⟨ne,cfg,kept⟩ := waiting ready.1 j mem openTask
  have base := projection (cur := cur) (b := b) (c := c) ok seed xs (arrived.symm ▸ now)
  rw [arrived] at base
  obtain ⟨entry,ds,t,start,size,trace,same,_⟩ := base
  obtain ⟨live,notified,u,steps,accurate,recorded⟩ :=
    returnStep (c := c) same ready worker clear found openTask now seen done
  obtain ⟨last,count,replayed⟩ := history steps
  refine ⟨live,notified,gone,saved _ ne,?_,cells,free,entry,ds ++ last,u,start,?_,
    joins trace replayed,accurate,recorded⟩
  · rw [saved _ ne,kept]; rfl
  · rw [List.length_append,size,count]; omega

#print axioms handover
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
