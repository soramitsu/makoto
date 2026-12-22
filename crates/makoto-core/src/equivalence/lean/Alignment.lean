
namespace MakotoLoop

/-- Expose one observation of the guard and body. A continuing step
resumes the original loop, even when that execution never terminates. -/
theorem unfoldStep {S O : Type} (step : S → Option (Sum S O)) (s : S) :
    loop step s = (step s).bind (fun x => match x with
      | .inl t => loop step t
      | .inr o => some o) := by
  apply Option.ext
  intro o
  rw [loop_iff]
  constructor
  · intro r
    cases r with
    | done e => rw [e]; rfl
    | more e tail => rw [e]; exact loop_iff.mpr tail
  · intro e
    cases h : step s with
    | none => rw [h] at e; contradiction
    | some x =>
      rw [h] at e
      cases x with
      | inl t => exact .more h (loop_iff.mp e)
      | inr v =>
        have eq : v = o := Option.some.inj e
        exact eq ▸ Run.done h

/-- Expose a finite prefix and leave the remaining execution in the goal.
This permits a peeled iteration to align with straight-line code. -/
noncomputable def peel {S O : Type} (step : S → Option (Sum S O)) : Nat → S → Option O
  | 0, s => loop step s
  | n + 1, s => (step s).bind (fun x => match x with
      | .inl t => peel step n t
      | .inr o => some o)

theorem peel_eq {S O : Type} (step : S → Option (Sum S O)) (fuel : Nat) (s : S) :
    peel step fuel s = loop step s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [peel, unfoldStep step s]
    simp only [ih]

/-- Expose only continuing steps. A terminal guard stays inside the
residual loop so it can be checked at a shared alignment point. -/
noncomputable def resume {S O : Type} (step : S → Option (Sum S O)) : Nat → S → Option O
  | 0, s => loop step s
  | k + 1, s => match step s with
      | some (.inl t) => resume step k t
      | _ => loop step s

theorem resume_eq {S O : Type} (step : S → Option (Sum S O)) (fuel : Nat) (s : S) :
    resume step fuel s = loop step s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [resume]
    split
    · next t e => rw [ih, unfoldStep step s, e]; rfl
    · rfl

/-- Advance by up to k + 1 continuing steps. When a lookahead observes
an exit or failure, stop before that guard so the next step checks it,
including any helper calls and writebacks it performs. -/
def stride {S O : Type} (step : S → Option (Sum S O)) : Nat → S → Option (Sum S O)
  | 0, s => step s
  | k + 1, s => match step s with
      | some (.inl t) => match stride step k t with
          | some (.inl u) => some (.inl u)
          | _ => some (.inl t)
      | other => other

private theorem strideRun {S O : Type} {step : S → Option (Sum S O)} {k : Nat} {s : S} {o : O}
    (h : match stride step k s with
      | some (.inl t) => Run step t o
      | some (.inr v) => v = o
      | none => False) : Run step s o := by
  induction k generalizing s with
  | zero =>
    rw [stride] at h
    split at h
    · exact .more (by assumption) h
    · subst o; exact .done (by assumption)
    · contradiction
  | succ k ih =>
    rw [stride] at h
    cases e : step s with
    | none => rw [e] at h; contradiction
    | some x =>
      rw [e] at h
      cases x with
      | inr v =>
        change v = o at h
        subst o
        exact .done e
      | inl t =>
        apply Run.more e
        cases next : stride step k t with
        | none => simp only [next] at h; exact h
        | some x =>
          cases x with
          | inr v => simp only [next] at h; exact h
          | inl u =>
            apply ih
            simp only [next] at h ⊢
            exact h

theorem of_stride {S O : Type} {step : S → Option (Sum S O)} {k : Nat} {s : S} {o : O}
    (h : loop (stride step k) s = some o) : loop step s = some o := by
  rw [loop_iff] at h ⊢
  induction h with
  | done e => apply strideRun (k := k); rw [e]
  | more e _ ih => apply strideRun (k := k); rw [e]; exact ih

/-- A shared invariant and decreasing rank need hold at alignment points.
The two executions may reach them in different numbers of iterations. -/
theorem pairedStride {S O : Type} (left right : S → Option (Sum S O)) (k m : Nat)
    (inv : S → Prop) (rank : S → Nat)
    (step : ∀ s, inv s → ∃ x, stride left k s = some x ∧ stride right m s = some x ∧
      (match x with
       | .inl next => inv next ∧ rank next < rank s
       | .inr _ => True))
    (s : S) (h : inv s) : ∃ o, loop left s = some o ∧ loop right s = some o := by
  obtain ⟨o, hl, hr⟩ := paired (stride left k) (stride right m) inv rank step s h
  exact ⟨o, of_stride hl, of_stride hr⟩

end MakotoLoop
