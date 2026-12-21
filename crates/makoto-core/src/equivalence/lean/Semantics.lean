import Std

namespace MakotoLoop

/-- A finite, successful execution. A step can continue with a new state, exit
with an observation (including mutable state), or fail by returning none. -/
inductive Run {S O : Type} (step : S → Option (Sum S O)) : S → O → Prop where
  | done {s o} : step s = some (.inr o) → Run step s o
  | more {s s' o} : step s = some (.inl s') → Run step s' o → Run step s o

theorem Run.deterministic {S O : Type} {step : S → Option (Sum S O)} {s : S} {a b : O}
    (ha : Run step s a) (hb : Run step s b) : a = b := by
  induction ha with
  | done h =>
    cases hb with
    | done h' => cases h.symm.trans h'; rfl
    | more h' _ => cases h.symm.trans h'
  | more h _ ih =>
    cases hb with
    | done h' => cases h.symm.trans h'
    | more h' tail =>
      cases h.symm.trans h'
      exact ih tail

/-- A nested loop returns a value exactly when it has a finite successful run.
Failure and divergence both give none, which the paired theorem rules out. -/
noncomputable def loop {S O : Type} (step : S → Option (Sum S O)) (s : S) : Option O := by
  classical
  exact if h : ∃ o, Run step s o then some (Classical.choose h) else none

theorem loop_iff {S O : Type} {step : S → Option (Sum S O)} {s : S} {o : O} :
    loop step s = some o ↔ Run step s o := by
  unfold loop
  split
  next h =>
    have r := Classical.choose_spec h
    constructor
    · intro e
      exact Option.some.inj e ▸ r
    · intro other
      exact congrArg some (r.deterministic other)
  next h =>
    exact ⟨(fun e => nomatch e), fun r => False.elim (h ⟨o, r⟩)⟩

/-- Related successors or identical terminal observations. -/
inductive Together {S T O : Type} (rel : S → T → Prop) : Sum S O → Sum T O → Prop where
  | more {s t} : rel s t → Together rel (.inl s) (.inl t)
  | done (o : O) : Together rel (.inr o) (.inr o)

/-- Total lockstep simulation for potentially different internal states. -/
theorem pairedRel {S T O : Type} (left : S → Option (Sum S O)) (right : T → Option (Sum T O))
    (inv : S → T → Prop) (rank : S → T → Nat)
    (step : ∀ s t, inv s t → ∃ x y, left s = some x ∧ right t = some y ∧
      Together (fun s' t' => inv s' t' ∧ rank s' t' < rank s t) x y)
    (s : S) (t : T) (h : inv s t) : ∃ o, loop left s = some o ∧ loop right t = some o := by
  simp only [loop_iff]
  induction eq : rank s t using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    obtain ⟨x, y, hl, hr, how⟩ := step s t h
    cases how with
    | done o => exact ⟨o, .done hl, .done hr⟩
    | @more u v hn =>
      obtain ⟨o, le, ri⟩ := ih (rank u v) (eq ▸ hn.2) u v hn.1 rfl
      exact ⟨o, .more hl le, .more hr ri⟩

/-- Identical internal states permit one shared invariant and rank. -/
theorem paired {S O : Type} (left right : S → Option (Sum S O))
    (inv : S → Prop) (rank : S → Nat)
    (step : ∀ s, inv s → ∃ x, left s = some x ∧ right s = some x ∧
      (match x with
       | .inl next => inv next ∧ rank next < rank s
       | .inr _ => True))
    (s : S) (h : inv s) : ∃ o, loop left s = some o ∧ loop right s = some o := by
  refine pairedRel left right (fun s t => s = t ∧ inv s) (fun s _ => rank s) ?_ s s ⟨rfl, h⟩
  intro a b hab
  obtain ⟨rfl, ha⟩ := hab
  obtain ⟨x, l, r, hx⟩ := step a ha
  refine ⟨x, x, l, r, ?_⟩
  cases x with
  | inl next => exact .more ⟨⟨rfl, hx.1⟩, hx.2⟩
  | inr o => exact .done o

private theorem one_toNat {w : Nat} (width : 0 < w) : (1 : BitVec w).toNat = 1 :=
  BitVec.toNat_one width

theorem increment {w : Nat} {v bound : BitVec w} (width : 0 < w) (h : v < bound) :
    v + 1 ≤ bound ∧ (~~~(v + 1)).toNat < (~~~v).toNat := by
  have hb := bound.isLt
  rw [BitVec.lt_def] at h
  have e : (v + 1).toNat = v.toNat + 1 := by
    rw [BitVec.toNat_add, one_toNat width, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.le_def, BitVec.toNat_not, BitVec.toNat_not, e]
  omega

theorem decrement {w : Nat} {v bound : BitVec w} (width : 0 < w) (h : bound < v) :
    bound ≤ v - 1 ∧ (v - 1).toNat < v.toNat := by
  rw [BitVec.lt_def] at h
  have pos : (1 : BitVec w) ≤ v := by
    rw [BitVec.le_def, one_toNat width]
    omega
  rw [BitVec.le_def, BitVec.toNat_sub_of_le pos, one_toNat width]
  omega

end MakotoLoop
