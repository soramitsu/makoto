import DataArithmeticSigned

/-! Transport a checked answer through the enlarged context and
    proposition-equivalent conclusion, or reject without adding any fact. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Premises
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Carriers.Live

def revise (s : Method) (p : Schema.Program) (g : Obligation) :=
  let h := enlarged p g
  let t := reduced s p g g.claim
  (decide (h.hyps.length ≠ g.hyps.length) || decide (t ≠ g.claim)) &&
    Regions.ask s p h t

def extra (s : Method) (p : Schema.Program) (g : Obligation) :=
  empty s p g g.claim || stepCheck s p g g.claim || matchesIdentity g (proposition p g.claim) || revise s p g || instanced s p g

variable {p : Schema.Program} {s : Method} {g : Obligation}

theorem valid [m : Meaning] (facts : Follows p m) (ok : extra s p g = true) :
    g.Valid p := by
  intro ρ fits hs
  rcases Bool.or_eq_true_iff.mp ok with other | last
  case inr =>
    have proof : Obligation.Valid p (Receipts.Indexed.prep p g) :=
      s.sound (c := .obligation (Receipts.Indexed.prep p g)) facts (Bool.and_eq_true_iff.mp last).2
    exact Receipts.Indexed.prepared proof ρ fits hs
  rcases Bool.or_eq_true_iff.mp other with before | second
  · rcases Bool.or_eq_true_iff.mp before with first | signed
    · rcases Bool.or_eq_true_iff.mp first with excluded | later
      · exact vacuous facts fits hs excluded
      exact advanced facts fits hs later
    exact (propositionSame facts g.claim).mp (identity fits hs signed)
  exact (same (s := s) facts fits hs g.claim).mp
    (Regions.asked (g := enlarged p g) facts fits (augmented facts hs)
      (Bool.and_eq_true_iff.mp second).2)

def method (fuel rounds : Nat) : Method where
  solve p c := (Optional.method fuel rounds).solve p c ||
    extra (Optional.method fuel rounds) p (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | fresh
    · exact (Optional.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (valid facts fresh)

theorem frontier {fuel depth : Nat} {t : Packet} :
    work (method fuel depth) p t =
      (work (Optional.method fuel depth) p t).filter
        (fun q => !extra (Optional.method fuel depth) p (Receipts.dutyOf (weaken q.1))) := by
  simp only [work,method,List.filter_filter,Bool.not_or,Bool.and_comm]

theorem reduces {fuel depth i : Nat} {t : Packet} {c : Claim}
    (left : (c,i) ∈ work (method fuel depth) p t) : (c,i) ∈ work (equations fuel) p t := by
  rw [frontier] at left
  exact Optional.reduces (List.mem_filter.mp left).1

#print axioms valid
#print axioms frontier
#print axioms reduces
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Premises
