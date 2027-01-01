import audit.NativeProof.RecordCallSource

namespace NativeProof.RecordCall

/-- A missing result suppresses the congruence entirely, including guards
previously collected for this pair of calls. The walk in `np_records.mkt`
marks the pair as unusable before breaking out of its loop. -/
def differences [DecidableEq T] (small : T → Bool) (fuel : Nat) :
    List (T × T) → Option (List (T × T))
  | [] => some []
  | (a,b) :: more =>
    if (if differing then decide (a ≠ b) else decide (a = b)) then
      if fuel > 0 ∧ small a ∧ small b then do
        let tail ← differences small (fuel-1) more
        return (a,b) :: tail
      else if discardPartial then none else some []
    else differences small fuel more

theorem differences_cover [DecidableEq T] (small : T → Bool) (pairs guards : List (T × T))
    (fuel : Nat) (read : differences small fuel pairs = some guards) :
    ∀ p ∈ pairs, p.1 = p.2 ∨ p ∈ guards := by
  induction pairs generalizing fuel guards with
  | nil => simp
  | cons pair more ih =>
    obtain ⟨a,b⟩ := pair
    by_cases same : a = b
    · subst b
      have tail : differences small fuel more = some guards := by
        simpa [differences, differing] using read
      intro p hp
      rcases List.mem_cons.mp hp with eq | rest
      · exact Or.inl (eq ▸ rfl)
      · exact ih _ _ tail _ rest
    · by_cases allowed : 0 < fuel ∧ small a ∧ small b
      · cases next : differences small (fuel-1) more with
        | none => simp [differences, differing, same, allowed, next] at read
        | some rest =>
          have eq : (a,b) :: rest = guards := by
            simpa [differences, differing, same, allowed, next] using read
          subst guards
          intro p hp
          rcases List.mem_cons.mp hp with eq | hm
          · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
          · exact (ih rest _ next p hm).imp_right (List.mem_cons_of_mem _)
      · simp [differences, differing, same, allowed, discardPartial] at read

structure Call (H T : Type) where
  head : H
  args : List T

def candidate [DecidableEq H] [DecidableEq T] (small : T → Bool)
    (fuel : Nat) (current prior : Call H T) : Option (List (T × T)) := do
  if (checkHead && decide (current.head ≠ prior.head)) ||
     (checkLength && decide (current.args.length ≠ prior.args.length)) then none else
    let guards ← differences small fuel (current.args.zip prior.args)
    if guards.isEmpty then none else some guards

private theorem same_arguments (eval : T → V) (a b : List T) (size : a.length = b.length)
    (agree : ∀ p ∈ a.zip b, eval p.1 = eval p.2) : a.map eval = b.map eval := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at size
    | cons y ys =>
      have head := agree (x,y) (by simp)
      have tail := ih ys (by simpa using size)
        (fun p hp => agree p (by simp [hp]))
      simp [head, tail]

/-- Interpret the fresh results as the actual results of the two source
applications. Every emitted guard list is sufficient under any interpretation
of the expression language and of the shared function. -/
theorem congruence [DecidableEq H] [DecidableEq T] (small : T → Bool) (fuel : Nat)
    (current prior : Call H T) (guards : List (T × T))
    (ok : candidate small fuel current prior = some guards)
    (eval : T → V) (applyFn : H → List V → R)
    (equal : ∀ p ∈ guards, eval p.1 = eval p.2) :
    applyFn current.head (current.args.map eval) = applyFn prior.head (prior.args.map eval) := by
  by_cases head : current.head = prior.head
  · by_cases size : current.args.length = prior.args.length
    · cases result : differences small fuel (current.args.zip prior.args) with
      | none => simp [candidate, checkHead, checkLength, head, size, result] at ok
      | some gs =>
        have ⟨_, same⟩ : gs ≠ [] ∧ gs = guards := by
          simpa [candidate, checkHead, checkLength, head, size, result] using ok
        subst guards
        have covered := differences_cover _ _ _ _ result
        have args := same_arguments eval current.args prior.args size fun p hp => by
          rcases covered p hp with id | premise
          · exact congrArg eval id
          · exact equal p premise
        rw [head,args]
    · simp [candidate, checkLength, size] at ok
  · simp [candidate, checkHead, head] at ok

end NativeProof.RecordCall
