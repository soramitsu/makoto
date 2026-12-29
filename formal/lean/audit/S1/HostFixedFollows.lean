import HostFixedAgreement
import DataLawRoutes

/-! The observation slots begin after the last specification function.
    Extending a model preserves the defining equations when the bodies
    only consult the original table. The acyclic and guarded countdown
    checks each supply that property without a separate syntax pass. -/
namespace Makoto.S1.Raw.Full.HostQuestions.Fixed
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {base : Meaning} {level : Nat → Nat}

def closedTable (p : Schema.Program) : Bool :=
  p.specFns.all fun f => says (fun j => decide (j < p.specFns.length)) f.body

theorem sameOriginal (p : Schema.Program) (obs : Host.Observe Inputs) (base : Meaning) :
    Same (extend p obs base) base (fun j => decide (j < p.specFns.length)) := by
  intro i inside
  exact ⟨funext (extendOriginal p obs base (of_decide_eq_true inside)),rfl⟩

/-- Preserve both value and truth equations for every argument list,
    including arguments outside a function's precondition. -/
private theorem preserves (obs : Host.Observe Inputs)
    (bodies : ∀ (i : Nat) (f : SpecFn) (xs : List Image), p.specFns[i]? = some f →
      @mean (extend p obs base) p (.given f xs) f.body = @mean base p (.given f xs) f.body)
    (eqs : Follows p base) : Follows p (extend p obs base) := by
  intro i f xs found
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  rw [bodies i f xs found,extendOriginal p obs base inside xs]
  exact eqs i f xs found

/-- This rule needs no ordering of the original functions and allows
    recursion whenever a model of the original equations is given. -/
theorem extendFollows (obs : Host.Observe Inputs) (closed : closedTable p = true)
    (eqs : Follows p base) : Follows p (extend p obs base) := by
  apply preserves obs _ eqs
  intro i f xs found
  exact (sameOriginal p obs base).mean _ _ (List.all_eq_true.mp closed f (List.mem_of_getElem? found))

theorem extendGrounded (obs : Host.Observe Inputs) (ok : grounded p level = true)
    (eqs : Follows p base) : Follows p (extend p obs base) := by
  apply preserves obs _ eqs
  intro i f xs found
  exact Same.mean (fun j h => sameOriginal p obs base j (Bool.and_eq_true_iff.mp h).1)
    _ _ (calls ok found)

theorem extendCountdown (obs : Host.Observe Inputs) (ok : Countdown.recognized p = true)
    (eqs : Follows p base) : Follows p (extend p obs base) := by
  apply preserves obs _ eqs
  intro i f xs found
  have checked : Countdown.admitted i f = true :=
    List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr found)
  apply Countdown.body _ checked
  intro j ys smaller
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  have inside : j < p.specFns.length := by unfold Countdown.smaller at smaller; omega
  exact ⟨extendOriginal p obs base inside ys,rfl⟩

/-- Obtain a joint model directly from either existing dependency
    check. Other modeled tables can use the general closure check. -/
def modeled (p : Schema.Program) (level : Nat → Nat) : Bool :=
  grounded p level || Countdown.recognized p || (Laws.modeled p level && closedTable p)

theorem jointModel (obs : Host.Observe Inputs) (ok : modeled p level = true) :
    ∃ m : Meaning, Follows p m ∧ @Agrees p obs m := by
  rcases Bool.or_eq_true_iff.mp ok with direct | checked
  · rcases Bool.or_eq_true_iff.mp direct with acyclic | guarded
    · exact ⟨_,extendGrounded obs acyclic (meaningFollows acyclic),extendAgrees p obs _⟩
    · exact ⟨_,extendCountdown obs guarded (Countdown.follows guarded),extendAgrees p obs _⟩
  · obtain ⟨has,closed⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨m,eqs⟩ := Laws.existsMeaning has
    exact ⟨_,extendFollows obs closed eqs,extendAgrees p obs m⟩

#print axioms extendFollows
#print axioms extendGrounded
#print axioms extendCountdown
#print axioms jointModel
end Makoto.S1.Raw.Full.HostQuestions.Fixed
