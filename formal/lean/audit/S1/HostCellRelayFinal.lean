import HostCellRelayTapes

/-! The model's invalid fallback is reachable exactly when the worker
    replay refuses a live selection. A completed replay rules it out,
    even when the parent can interrupt the worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {r : Nat} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a : Table} {q t : Start}

def Completed (p : Schema.Program) (b : Raw.Budget) (a : Table) :=
  ∃ n u, Continuous.Rounds.trace p b n a = some u ∧ u.tasks.read 2 = some (.done 14 Raw.Full.unit)

def Blocked (p : Schema.Program) (b : Raw.Budget) (a : Table) :=
  ∃ n u, Continuous.Rounds.trace p b n a = some u ∧ Refused p b u

private theorem boundary (now : Outcome p f k cells b a) (fuel : left b a < r) :
    Completed p b a ∨ Blocked p b a := by
  induction r generalizing a with
  | zero => omega
  | succ n ih =>
    rcases now with ⟨w,live,ready⟩|⟨done,_⟩
    · cases go : Continuous.Rounds.next p b a with
      | none => exact .inr ⟨0,a,rfl,⟨w,live⟩,go⟩
      | some v =>
        have lt := decreases go
        rcases ih (turn ready live go) (by omega) with ⟨j,u,ran,done⟩|⟨j,u,ran,blocked⟩
        · exact .inl ⟨j+1,u,by rw [Continuous.Rounds.trace,go]; exact ran,done⟩
        exact .inr ⟨j+1,u,by rw [Continuous.Rounds.trace,go]; exact ran,blocked⟩
    exact .inl ⟨0,a,rfl,done⟩

theorem Completed.excludes (done : Completed p b a) : ¬ Blocked p b a := by
  obtain ⟨m,u,run,last⟩ := done
  rintro ⟨n,v,go,⟨w,live⟩,none⟩
  rcases (show m ≤ n ∨ n < m by omega) with le|lt
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Continuous.Rounds.append,run,Option.bind_some] at go
    cases j with
    | zero => cases go; cases Option.some.inj (live.symm.trans last)
    | succ j =>
      rw [Continuous.Rounds.trace,(Continuous.Rounds.finish last).1] at go
      contradiction
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [show n.succ + j = n + (j+1) by omega,Continuous.Rounds.append,go,Option.bind_some,
    Continuous.Rounds.trace,none] at run
  contradiction

theorem Stable.blocked (h : Stable p f k name b q t r a) :
    Tasks.Reachable (mixed p b) (.running a) (.fault .invalid) ↔ Blocked p b a := by
  constructor
  · intro invalid
    obtain ⟨n,path,ids,beg,run,finish⟩ := Decision.scheduled invalid
    have stop : Decision.Stopped (mixed p b) (path n) := by
      rw [finish]; intro y step; cases step
    rcases (h.bound run beg).2.1 stop with limit|⟨_,j,u,_,ran,refused⟩
    · rw [limit] at finish; cases finish
    exact ⟨j,u,ran,refused⟩
  rintro ⟨n,u,ran,⟨_,live⟩,blocked⟩
  rcases repeated h.current ran with ⟨w,read,ready⟩|⟨done,_⟩
  · have valid := h.payloads.along h.current ran
    obtain ⟨_,_,slot,fire⟩ := (valid.refused ready read blocked _).mpr rfl
    exact .step ((workers h.current ran).extend _ .refl) (.schedule slot fire)
  cases Option.some.inj (live.symm.trans done)

theorem Stable.verdict (h : Stable p f k name b q t r a) :
    Tasks.Reachable (mixed p b) (.running a) (.fault .limit) ∧
    (Completed p b a ↔ ¬ Tasks.Reachable (mixed p b) (.running a) (.fault .invalid)) := by
  constructor
  · rcases h.parent with ⟨live,_⟩|⟨live,_⟩
    · have first : Tasks.Step (mixed p b) (.running a) (.running (a.resume 1 10 t)) :=
        .schedule live (by rw [h.action.move]; exact .next)
      exact .step (.step .refl first) (.schedule (i := 1) (t := 10) (q := t) rfl
        (by rw [h.action.cutoff]; exact .fault))
    exact .step .refl (.schedule live (by rw [h.action.cutoff]; exact .fault))
  rw [h.blocked]
  constructor
  · exact Completed.excludes
  intro no
  exact (boundary h.current (Nat.lt_succ_self _)).resolve_right no

#print axioms Completed.excludes
#print axioms Stable.blocked
#print axioms Stable.verdict
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
