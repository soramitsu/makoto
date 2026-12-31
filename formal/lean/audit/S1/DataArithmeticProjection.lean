import DataArithmeticFormula
import HostMixedReceiptAliases

/-! Run the extra edges on a measured goal, retaining every user
    hypothesis that supplies an edge. Bound the optional alias pass. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def additional (g : Obligation) :=
  g.hyps ++ (g.hyps.flatMap consequences ++ gather g.claim)

def augmented (rounds : Nat) (g : Obligation) :=
  formula (Ranges.network (additional g)) rounds g.claim

def prepared (g : Obligation) :=
  Receipts.Sequences.question (Receipts.Intervals.split g)

def comparisons (rounds : Nat) (g : Obligation) :=
  let x := prepared g
  augmented rounds x || (x.hyps.length ≤ 80 &&
    augmented rounds (Receipts.Focus.simplify x))

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation} {n : Nat}

theorem introduced (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (additional g) := by
  intro h mem
  rcases List.mem_append.mp mem with old | fresh
  · exact facts _ old
  rcases List.mem_append.mp fresh with more | measured
  · obtain ⟨t,haveT,generated⟩ := List.mem_flatMap.mp more
    exact consequent (facts _ haveT) _ generated
  exact observed _ _ measured

theorem sufficient (ok : augmented n g = true) : g.Valid p :=
  fun _ _ facts => holds (Ranges.justified (introduced (g := g) facts)) ok

theorem compared (ok : comparisons n g = true) : g.Valid p := by
  apply Receipts.Intervals.combined
  apply Receipts.Sequences.justified
  simp only [comparisons,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with direct|⟨_,aliases⟩
  · exact sufficient direct
  exact Receipts.Focus.simplified (sufficient aliases)

#print axioms introduced
#print axioms sufficient
#print axioms compared
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
