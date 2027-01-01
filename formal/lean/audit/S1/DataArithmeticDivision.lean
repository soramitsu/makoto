import DataArithmeticEuclid
import DataArithmeticQuotient
import DataArithmeticSumFacts

/-! Try the checked Euclidean identities and interval rules, then
    a single Boolean split for short comparison goals. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def comparisonsOnly : Term → Bool
  | .bin .le .. | .bin .lt .. | .bin .ge .. | .bin .gt .. => true
  | .bin .and a b => comparisonsOnly a && comparisonsOnly b
  | _ => false

def applyRules (n : Nat) (g : Obligation) :=
  divided g ||
    identity g.binders (Ranges.network (Receipts.Intervals.split g).hyps) n g.claim ||
    (g.hyps.length ≤ 48 && comparisonsOnly g.claim && Bands.fork (check (n+4)) 1 g)

variable [Meaning] {p : Schema.Program} {n : Nat} {g : Obligation}

theorem valid (ok : applyRules n g = true) : g.Valid p := by
  simp only [applyRules,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with (division | equation) | ⟨_,bounds⟩
  · exact boundedValue division
  · apply Receipts.Intervals.combined
    intro ρ typed facts
    exact reconstructed typed (Ranges.justified facts) equation
  exact Bands.forked correct bounds

open Carriers.Live

def method (fuel rounds : Nat) : Method where
  solve p c := (Bands.refined fuel rounds).solve p c || applyRules rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | new
    · exact (Bands.refined fuel rounds).sound facts old
    exact Receipts.asDuty.mp (valid new)

omit [Meaning] in
theorem retained {fuel : Nat} {c : Claim}
    (ok : (Bands.refined fuel n).solve p c = true) :
    (method fuel n).solve p c = true := Bool.or_eq_true_iff.mpr (.inl ok)

#print axioms valid
#print axioms retained
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
