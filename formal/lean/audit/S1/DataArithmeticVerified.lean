import DataArithmeticConsequences

/-! Try a bounded extension of the public solver. Failure or an
    exhausted budget leaves the input claim to the caller. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def affine (n : Nat) (g : Obligation) :=
  comparisons n g || casesAt n (prepared g)

def aliases (n : Nat) (g : Obligation) :=
  let x := Receipts.Focus.simplify (Receipts.Intervals.split g)
  check n x || derived n x || stronger n x

def extended (n : Nat) (g : Obligation) :=
  simple n g || (g.hyps.length ≤ 80 && (affine n g || aliases n g))

variable [Meaning] {p : Schema.Program} {g : Obligation} {n : Nat}

theorem byOrder (ok : affine n g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with direct | enhanced
  · exact compared direct
  exact Receipts.Intervals.combined (Receipts.Sequences.justified (byCases enhanced))

theorem byAliases (ok : aliases n g = true) : g.Valid p := by
  apply Receipts.Intervals.combined
  apply Receipts.Focus.simplified
  simp only [aliases,Bool.or_eq_true] at ok
  rcases ok with (early | link) | late
  · exact valid early
  · exact deduced link
  exact strongerValid late

theorem verified (ok : extended n g = true) : g.Valid p := by
  simp only [extended,Bool.and_eq_true,Bool.or_eq_true] at ok
  rcases ok with early | ⟨_,direct | reduced⟩
  · exact simpleValid early
  · exact byOrder direct
  exact byAliases reduced

#print axioms byOrder
#print axioms byAliases
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
