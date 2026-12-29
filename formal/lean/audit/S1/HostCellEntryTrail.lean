import HostCellEntryTravel

/-! An induction over all paths, including all task interleavings.
    While the scheduler has not started the remaining search must
    still produce the original handoff and the live prefix must be
    an execution of the ordinary engine. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : HostBox.Memory obs} {z : Raw.Config Raw.Window} {rest : Driver obs}
variable {x y : Phase obs} {out : PoolState obs}

def Trail (p : Schema.Program) (a : HostBox.Request obs) (q : Node obs) (f : Func)
    (c : Raw.Config Raw.Window) (t : Store) (rest : Driver obs) : Phase obs → Prop
  | .core n z u => seek p f a.budget a.oracle n z u = some q ∧
      ∃ k, k + n = a.fuel ∧
        Live Raw.machine (engine obs a.oracle) p f a.budget k c (HostBox.start a f t) z u
  | .jobs out => Tasks.Reachable (machine p a.budget a.oracle rest) (Tasks.initial a.fid q) out
  | .refused => False

theorem Trail.after (ok : Trail p a q f c t rest x) (step : Step p f a rest x y) :
    Trail p a q f c t rest y := by
  cases step with
  | spent => exact absurd ok.1 (by simp [seek])
  | jobs go => exact Tasks.Reachable.step ok go
  | @core n z u =>
    obtain ⟨hit,k,used,live⟩ := ok
    rw [unroll] at hit
    cases h : one p f a z u with
    | refused => rw [h] at hit; contradiction
    | switchAt r =>
      rw [h] at hit
      have eq : r = q := Option.some.inj hit
      cases eq
      exact Tasks.Reachable.refl
    | more y v =>
      rw [h] at hit
      obtain ⟨d,go,rfl,rfl⟩ := moved h
      exact ⟨hit,k+1,by omega,appendLive live (.more go (.here _ _))⟩

theorem Opening.trail (h : Opening p a q f c t)
    (path : Reach p f a rest (origin a f c t) x) : Trail p a q f c t rest x := by
  induction path with
  | refl => exact ⟨exactSearch.mpr h.arrived,0,Nat.zero_add _,.here _ _⟩
  | more _ go ih => exact Trail.after ih go

theorem Opening.exactTasks (h : Opening p a q f c t) :
    Reach p f a rest (origin a f c t) (.jobs out) ↔
      Tasks.Reachable (machine p a.budget a.oracle rest) (Tasks.initial a.fid q) out :=
  ⟨h.trail, h.runs⟩

theorem Opening.preserves (h : Opening p a q f c t)
    (path : Reach p f a rest (origin a f c t) (.core n z u)) :
    Inventory a f t u ∧ 0 < u.stock.length ∧
    (∃ k, k + n = a.fuel ∧ k + Raw.rank a.budget z ≤ Raw.rank a.budget c) ∧
    Reach p f a rest (.core n z u) (.jobs (Tasks.initial a.fid q)) := by
  obtain ⟨hit,k,used,live⟩ := h.trail path
  obtain ⟨stock,rank⟩ := h.inventory live
  have pos : 0 < n := by cases n <;> first | contradiction | omega
  exact ⟨stock,HostReserve.remaining live (by omega),⟨k,used,rank⟩,reaches hit⟩

#print axioms Trail.after
#print axioms Opening.trail
#print axioms Opening.exactTasks
#print axioms Opening.preserves

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
