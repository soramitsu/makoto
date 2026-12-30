import DataArithmeticSplit
import DataArithmeticPrefixes
import DataArithmeticExclusions

/-! Combine strict bounds and guard elimination under projected facts.
    Keep all earlier conclusions and their original positions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def update (n : Nat) (g : Obligation) :=
  refineBounds n (measure n (prepared g))

def boolSplit : Term → Bool
  | .bin .or a b => candidate a && candidate b
  | _ => false

def tryAgain (n : Nat) (g : Obligation) :=
  let x := update n g
  review n x || (g.hyps.any boolSplit && under n (enrich x))

def supplement (n : Nat) (g : Obligation) :=
  let x := Receipts.Focus.focus g
  tryAgain n x || (decide (128 < g.hyps.length) && casesAt n (prepared x))

def extending (n : Nat) (g : Obligation) :=
  checkGoal n g || supplement n g

variable [Meaning] {p : Schema.Program} {g : Obligation} {n : Nat}

theorem rechecked (ok : tryAgain n g = true) : g.Valid p := by
  apply Receipts.Intervals.combined
  apply Receipts.Sequences.justified
  intro ρ typed facts
  have size := measured (g := prepared g) (n := n) facts
  have source := refined (g := measure n (prepared g)) (n := n) typed size
  rcases Bool.or_eq_true_iff.mp ok with direct | next
  · exact reviewed direct ρ typed source
  exact sound (Bool.and_eq_true_iff.mp next).2 ρ typed (enriched (g := update n g) source)

theorem supported (ok : supplement n g = true) : g.Valid p := by
  apply Receipts.Focus.restore
  rcases Bool.or_eq_true_iff.mp ok with direct | focused
  · exact rechecked direct
  exact Receipts.Intervals.combined
    (Receipts.Sequences.justified (byCases (Bool.and_eq_true_iff.mp focused).2))

theorem extended (ok : extending n g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with base | more
  · exact verified base
  exact supported more

open Carriers.Live

def combined (fuel rounds : Nat) : Method where
  solve p c := (Splicing.method fuel rounds).solve p c || supplement rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | new
    · exact (Splicing.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (supported new)

#print axioms rechecked
#print axioms supported
#print axioms extended
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
