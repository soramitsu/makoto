import HostTypedChargeExact
import HostFuelBound

/-! Infinite input is an oracle indexed by the answer number. For a
    fixed stack-depth bound, expose the whole state of the execution
    that has enough steps to process its first n answers. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Stream
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)} {fid depth n m k : Nat} {seed : Seed}
    {read : Nat → Answer V}

def history {α : Type} (read : Nat → α) : Nat → List α
  | 0 => []
  | n+1 => history read n ++ [read n]

theorem length {α : Type} (read : Nat → α) (n : Nat) : (history read n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history,ih]

theorem extension {α : Type} (read : Nat → α) (le : n ≤ m) :
    ∃ ys, history read m = history read n ++ ys := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact ⟨[],(List.append_nil _).symm⟩
  | succ k ih =>
    obtain ⟨ys,eq⟩ := ih
    exact ⟨ys ++ [read (n+k)],by rw [← List.append_assoc,← eq];rfl⟩

def state (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (n : Nat) :=
  run cur p ⟨n,depth⟩ c (initial cur p fid seed) (history read n)

theorem funded (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (n : Nat) :
    (state cur p depth c fid seed read n).pool.stop ≠ .fault .steps :=
  covered (by simp [initial]) (by simp [initial,length])

theorem clock (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (read : Nat → Answer V) (n k : Nat) :
    let ref := state cur p depth c fid seed read n
    let out := run cur p ⟨k,depth⟩ c (initial cur p fid seed) (history read n)
    ref.pool.spent ≤ n ∧
    (out.pool.stop = .fault .steps ↔ k < ref.pool.spent) ∧
    (ref.pool.spent ≤ k → out = ref) := by
  have h := exactClock cur p ⟨k,depth⟩ c fid seed (history read n)
  simp only [cost,length] at h
  refine ⟨h.1,h.2.2.1,fun enough => ?_⟩
  exact (if_pos enough).mp h.2.2.2

theorem continueAt (le : n ≤ m) (cur : Raw.Cursor C) (p : Schema.Program)
    (depth : Nat) (c : Codes V) (fid : Nat) (seed : Seed) (read : Nat → Answer V) :
    ∃ ys, history read m = history read n ++ ys ∧
      state cur p depth c fid seed read m =
        run cur p ⟨m,depth⟩ c (state cur p depth c fid seed read n) ys := by
  obtain ⟨ys,eq⟩ := extension read le
  obtain ⟨bound,_,paid⟩ := clock cur p depth c fid seed read n m
  refine ⟨ys,eq,?_⟩
  rw [← paid (Nat.le_trans bound le)]
  simp only [state,eq,run,List.foldl_append]

theorem finalAt (halt : (state cur p depth c fid seed read n).pool.stop ≠ .live) (le : n ≤ m) :
    state cur p depth c fid seed read m = state cur p depth c fid seed read n := by
  obtain ⟨ys,_,run⟩ := continueAt le cur p depth c fid seed read
  exact run.trans (stopped _ _ _ _ _ ys halt)

#print axioms length
#print axioms extension
#print axioms funded
#print axioms clock
#print axioms continueAt
#print axioms finalAt
end Makoto.S1.Cooperative.Network.Typed.Charge.Stream
