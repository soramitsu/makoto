import DataLemmaLaw
import DataLemmaSum
import DataLemmaDigits
import DataWorkspaceModel
import DataCountdown

/-! Call-site derivations used by the finite package verifier and observer. -/
namespace Makoto.S1.Raw.Full.Goal.Laws
open Schema
set_option autoImplicit false

def modeled (p : Program) (level : Nat → Nat) : Bool :=
  grounded p level || SumLaw.recognized p || WorkspaceModel.recognized p || Countdown.recognized p

def accepts (p : Program) (g : Obligation) : Bool :=
  Law.accepts p g || SumLaw.accepts p g || DigitLaw.accepts p g

variable {p : Program} {g : Obligation} {level : Nat → Nat}

theorem existsMeaning (ok : modeled p level = true) : ∃ m, Follows p m := by
  rcases Bool.or_eq_true_iff.mp ok with prior | countdown
  case inr => exact ⟨_,Countdown.follows countdown⟩
  rcases Bool.or_eq_true_iff.mp prior with first | workspace
  · rcases Bool.or_eq_true_iff.mp first with ready | sum
    · exact ⟨_,meaningFollows ready⟩
    · exact ⟨_,SumLaw.follows sum⟩
  · exact ⟨_,WorkspaceModel.follows workspace⟩

theorem valid [m : Meaning] (eqs : Follows p m) (ok : accepts p g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with first | digits
  · rcases Bool.or_eq_true_iff.mp first with scalar | sum
    · exact Law.valid eqs scalar
    · exact SumLaw.valid eqs sum
  · exact DigitLaw.valid eqs digits

#print axioms existsMeaning
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Laws
