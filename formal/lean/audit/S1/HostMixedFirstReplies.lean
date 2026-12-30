import HostMixedFirstPair

/-! A failed spawn leaves the parent alone. On success either
    task can move first. Retain the complete set of successors
    even when a handler gives a different action. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace FirstPair
variable {obs : Machine.Obs} {m : Driver obs} {r : Pool obs}
    {v q w c : Node obs} {j : Nat} {z : PoolState obs}

def choices (m : Driver obs) (r : Pool obs) (j : Nat) (v c : Node obs) : Prop :=
  (∃ y, Tasks.Fire m r 1 10 (m.dispatch v) y ∨ Tasks.Fire m r j 14 (m.dispatch c) y) ∧
  (∀ y, Tasks.Fire m r 1 10 (m.dispatch v) y → Safe m y) ∧
  (∀ y, Tasks.Fire m r j 14 (m.dispatch c) y → Safe m y)

theorem alternate (both : Live r j v c) :
    Safe m (.running r) ↔ choices m r j v c := by
  constructor
  · intro safe
    obtain ⟨y,go⟩ := (safe _ .refl).2 r rfl
    exact ⟨⟨y,(schedule both).mp go⟩,
      fun _ h => later (.step .refl ((schedule both).mpr (.inl h))) safe,
      fun _ h => later (.step .refl ((schedule both).mpr (.inr h))) safe⟩
  rintro ⟨⟨y,hit⟩,left,right⟩ z path
  rcases front path with rfl | ⟨u,step,tail⟩
  · exact ⟨by simp,fun _ _ => ⟨_,(schedule both).mpr hit⟩⟩
  exact ((schedule both).mp step).elim (fun h => left u h z tail) (fun h => right u h z tail)

def replies (m : Driver obs) (r : Pool obs) (child : Node obs) (k : Option Nat → Node obs) : Prop :=
  let refused := r.resume 1 10 (k none)
  let launched := Tasks.Selection.fork r 1 10 14 child k true
  Enabled m refused (m.dispatch (k none)) ∧
    choices m launched r.tasks.next (k (some r.tasks.next)) child

theorem forked (one : Only r v) (fresh : r.tasks.next ≠ 1)
    (child : Node obs) (k : Option Nat → Node obs) :
    (Safe m (.running (Tasks.Selection.fork r 1 10 14 child k false)) ∧
      Safe m (.running (Tasks.Selection.fork r 1 10 14 child k true))) ↔
    replies m r child k :=
  and_congr (one.resume (k none)).enabled (alternate (issued one fresh child k))

theorem ready (one : Only r v) (fresh : r.tasks.next ≠ 1)
    {child : Node obs} {k : Option Nat → Node obs}
    (no : m.dispatch (k none) = .next q)
    (yes : m.dispatch (k (some r.tasks.next)) = .next w)
    (worker : m.dispatch child = .next c) :
    let selected := Tasks.Selection.fork r 1 10 14 child k true
    replies m r child k ↔
      Safe m (.running ((r.resume 1 10 (k none)).resume 1 10 q)) ∧
      Safe m (.running (selected.resume 1 10 w)) ∧
      Safe m (.running (selected.resume r.tasks.next 14 c)) := by
  intro selected
  unfold replies
  dsimp only
  rw [no]
  exact and_congr (single .next (by intro _ h;cases h;rfl))
    ((alternate (issued one fresh child k)).symm.trans (moves (issued one fresh child k) yes worker))

#print axioms alternate
#print axioms forked
#print axioms ready
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
