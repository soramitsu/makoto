import HostTypedHeightTick

/-! Compute the least depth needed by the whole schedule with a
    fixed step clock. The maximum includes pushes by suspended
    tasks and callbacks, even if every frame is gone by the end. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Height
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V} {k n d : Nat}

variable [DecidableEq V] {xs : List (Answer V)}

def runHeight (cur : Raw.Cursor C) (p : Schema.Program) (k : Nat) (c : Codes V) :
    System C V → List (Answer V) → Nat × System C V
  | s,[] => (0,s)
  | s,a::xs =>
    let g := fun d => tick cur p ⟨k,d⟩ c s a
    let rest := runHeight cur p k c (g (cap s)) xs
    (max (predict (cap s) g) rest.1,rest.2)

theorem replay (cur : Raw.Cursor C) (p : Schema.Program) (k : Nat) (c : Codes V)
    (s : System C V) (xs : List (Answer V)) (ok : s.pool.stop ≠ .fault .depth) :
    let r := runHeight cur p k c s xs
    Law r.1 r.2 (fun d => run cur p ⟨k,d⟩ c s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨ok,fun _ => ⟨fun _ => rfl,fun low => by simp [runHeight] at low⟩⟩
  | cons a xs ih =>
    let g := fun d => tick cur p ⟨k,d⟩ c s a
    let u := g (cap s)
    let height := predict (cap s) g
    let rest := runHeight cur p k c u xs
    have now : Law height u g := one cur p k c s a ok
    have later : Law rest.1 rest.2 (fun d => run cur p ⟨k,d⟩ c u xs) := ih u now.1
    change Law (max height rest.1) rest.2 (fun d => run cur p ⟨k,d⟩ c (g d) xs)
    refine ⟨later.1,?_⟩
    intro d
    dsimp only
    by_cases room : height ≤ d
    · rw [(now.2 d).1 room]
      exact ⟨fun both => (later.2 d).1 (by omega),fun low => (later.2 d).2 (by omega)⟩
    have early := (now.2 d).2 (Nat.lt_of_not_ge room)
    have stoppedAt : (g d).pool.stop ≠ .live := by simp [early]
    rw [Network.stopped _ _ _ _ _ _ stoppedAt]
    exact ⟨fun both => by omega,fun _ => early⟩

theorem threshold (cur : Raw.Cursor C) (p : Schema.Program) (k : Nat) (c : Codes V)
    (s : System C V) (xs : List (Answer V)) (ok : s.pool.stop ≠ .fault .depth) (d : Nat) :
    let r := runHeight cur p k c s xs
    let u := run cur p ⟨k,d⟩ c s xs
    (u = r.2 ↔ r.1 ≤ d) ∧ (u.pool.stop = .fault .depth ↔ d < r.1) := by
  obtain ⟨safe,all⟩ := replay cur p k c s xs ok
  obtain ⟨high,low⟩ := all d
  dsimp only at high low ⊢
  refine ⟨⟨fun same => ?_,high⟩,⟨fun fault => ?_,low⟩⟩
  · apply Nat.le_of_not_gt
    intro small
    have bad := low small
    rw [same] at bad
    exact safe bad
  apply Nat.lt_of_not_ge
  intro good
  rw [high good] at fault
  exact safe fault

#print axioms replay
#print axioms threshold
end Makoto.S1.Cooperative.Network.Typed.Charge.Height
