import DataArithmeticPolarity
import DataArithmeticDifferences

/-! Check short case splits using both alternatives of a disjunction
    that actually occurs in the original premises. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def review (n : Nat) (g : Obligation) :=
  boolean (Ranges.network (additional g)) n true g.claim

def stronger (n : Nat) (g : Obligation) :=
  boolean (strengthen (Ranges.network (additional g)) n g) n true g.claim

def checkedBranch (n : Nat) (g : Obligation) :=
  review n g || (g.hyps.length ≤ 80 && review n (Receipts.Focus.simplify g))

def assumeThat (g : Obligation) (a : Term) : Obligation :=
  {g with hyps := Receipts.Intervals.pieces a ++ g.hyps}

def branch (n : Nat) (g : Obligation) : Term → Bool
  | .bin .or a b => checkedBranch n (assumeThat g a) && checkedBranch n (assumeThat g b)
  | _ => false

def relevant : Term → Bool
  | .bin .or .. => true
  | _ => false

def casesAt (n : Nat) (g : Obligation) : Bool :=
  stronger n g || ((g.hyps.reverse.filter relevant).take 4).any (branch n g)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation} {a : Term} {n : Nat}

theorem reviewed (ok : review n g = true) : g.Valid p :=
  fun _ _ facts => (polar (Ranges.justified (introduced (g := g) facts)) ok).mpr rfl

theorem strongerValid (ok : stronger n g = true) : g.Valid p :=
  fun _ _ facts => (polar (strengthened (Ranges.justified (introduced (g := g) facts))) ok).mpr rfl

theorem branchValid (ok : checkedBranch n g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with direct | reduced
  · exact reviewed direct
  exact Receipts.Focus.simplified (reviewed (Bool.and_eq_true_iff.mp reduced).2)

theorem assumed (facts : Receipts.Agreement.TrueAt p ρ g.hyps) (yes : a.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (assumeThat g a).hyps := by
  intro x mem
  rcases List.mem_append.mp mem with l | r
  · exact Receipts.Intervals.implied yes x l
  exact facts x r

theorem byCases (ok : casesAt n g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with direct | fork
  · exact strongerValid direct
  intro ρ typed facts
  obtain ⟨t,mem,pass⟩ := List.any_eq_true.mp fork
  have yes := facts t (List.mem_reverse.mp (List.mem_filter.mp (List.mem_of_mem_take mem)).1)
  unfold branch at pass
  split at pass <;> try contradiction
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp pass
  rw [Term.holdsOr] at yes
  rcases yes with left | right
  · exact branchValid l ρ typed (assumed facts left)
  exact branchValid r ρ typed (assumed facts right)

#print axioms reviewed
#print axioms strongerValid
#print axioms branchValid
#print axioms assumed
#print axioms byCases
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
