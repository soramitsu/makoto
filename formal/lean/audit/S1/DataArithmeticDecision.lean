import DataArithmeticFork
import DataArithmeticGuards
import DataArithmeticPartition

/-! Use bounded Boolean splitting followed by a range partition.
    Retain each prior success on its original input. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def solve (n : Nat) (g : Obligation) :=
  fork (leaf n) 2 g || (g.hyps.length ≤ 64 && g.hyps.any (partition n g))

theorem justified [Meaning] {p : Schema.Program} {g : Obligation} {n : Nat}
    (ok : solve n g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with split | direct
  · exact forked leafValid split
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp direct).2
  exact partitioned hit

open Carriers.Live

def refined (fuel rounds : Nat) : Method where
  solve p c := (Bands.method fuel rounds).solve p c || solve rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | new
    · exact (Bands.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (justified new)

variable {p : Schema.Program} {t : Packet} {c : Claim} {i fuel rounds : Nat}

theorem retains (ok : (Arithmetic.method fuel rounds).solve p c = true) :
    (refined fuel rounds).solve p c = true := by
  simp [refined,method,Splicing.combined,Splicing.method,ok]

theorem reduces (left : (c,i) ∈ work (refined fuel rounds) p t) :
    (c,i) ∈ work (Arithmetic.method fuel rounds) p t := by
  obtain ⟨index,miss⟩ := originalIndex.mp left
  refine originalIndex.mpr ⟨index,Bool.eq_false_iff.mpr ?_⟩
  intro old
  have kept := retains old
  rw [miss] at kept
  contradiction

#print axioms justified
#print axioms retains
#print axioms reduces
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
