import DataArithmeticGroundEvaluate

/-! Close concrete predicates after resolving their arguments.
    For a case split, leave the branches untouched until a binding is opened. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ClosedTerms
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Carriers.Live

def applyAliases (n : Nat) (hs : List Term) : Term → Term
  | .app i args => .app i (Expansion.resolve hs n args)
  | .pick ty j x a b c => .pick ty j x (Expansion.resolve hs n a) b c
  | t => Receipts.Agreement.formula hs t

def additional (p : Schema.Program) (fuel rounds : Nat) (g : Obligation) : Bool :=
  check p (fuel * 8) (applyAliases (fuel + rounds) g.hyps g.claim)

variable {p : Schema.Program} {g : Obligation} {t : Packet} {i fuel n : Nat}

theorem aliases [Meaning] {ρ : Valuation} {hs : List Term}
    (facts : Receipts.Agreement.TrueAt p ρ hs) (depth : Nat) (a : Term) :
    (applyAliases depth hs a).holds p ρ ↔ a.holds p ρ := by
  unfold applyAliases
  split
  · rw [Term.holdsApp,Term.holdsApp,Expansion.resolved facts]
  · rw [Term.holdsPick,Term.holdsPick,Expansion.resolved facts]
  exact Receipts.Agreement.sameTruth facts _

theorem valid [m : Meaning] (facts : Follows p m) (ok : additional p fuel n g = true) :
    g.Valid p := by
  intro ρ _ hs
  exact (aliases hs (fuel+n) g.claim).mp (holds facts ρ ok)

def method (fuel rounds : Nat) : Method where
  solve p c := (Expansion.method fuel rounds).solve p c ||
    additional p fuel rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | fresh
    · exact (Expansion.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (valid facts fresh)

theorem frontier :
    work (method fuel n) p t =
      (work (Expansion.method fuel n) p t).filter
        (fun q => !additional p fuel n (Receipts.dutyOf (weaken q.1))) := by
  simp only [work,method,List.filter_filter,Bool.not_or,Bool.and_comm]

theorem reduces {c : Claim} (left : (c,i) ∈ work (method fuel n) p t) :
    (c,i) ∈ work (equations fuel) p t := by
  rw [frontier] at left
  exact Expansion.reduces (List.mem_filter.mp left).1

#print axioms aliases
#print axioms valid
#print axioms frontier
#print axioms reduces
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ClosedTerms
