import DataArithmeticCongruent
import DataArithmeticStrict

/-! Assume a positive implication premise locally and discharge
    the conclusion under only established facts. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def evaluate (n : Nat) (g : Obligation) :=
  let x := expand n g
  let es := tighten (Ranges.network (additional x)) n x
  boolean es n true x.claim || congruent x.hyps es n x.claim

def under (n : Nat) (g : Obligation) : Bool :=
  match g.claim with
  | .bin .imp a b => evaluate n {assumeThat g a with claim := b}
  | _ => evaluate n g

def checkGoal (n : Nat) (g : Obligation) :=
  g.hyps.length ≤ 80 && under n (Receipts.Intervals.split g)

variable [Meaning] {p : Schema.Program} {g : Obligation} {n : Nat}

theorem evaluated (ok : evaluate n g = true) : g.Valid p := by
  intro ρ typed facts
  have fresh := expanded (g := g) (n := n) facts
  have known := Ranges.justified (introduced (g := expand n g) fresh)
  have edges := tightened (n := n) (g := expand n g) typed fresh known
  rcases Bool.or_eq_true_iff.mp ok with numeric | equal
  · exact (polar edges numeric).mpr rfl
  exact congruentTrue fresh edges equal

theorem sound (ok : under n g = true) : g.Valid p := by
  unfold under at ok
  split at ok
  · rename_i a b eq
    intro ρ typed facts
    rw [eq,Term.holdsImp]
    intro yes
    exact evaluated ok ρ typed (assumed (g := g) facts yes)
  exact evaluated ok

theorem verified (ok : checkGoal n g = true) : g.Valid p :=
  Receipts.Intervals.combined (sound (Bool.and_eq_true_iff.mp ok).2)

open Carriers.Live

def method (fuel rounds : Nat) : Method where
  solve p c := (Arithmetic.method fuel rounds).solve p c || checkGoal rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | new
    · exact (Arithmetic.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (verified new)

#print axioms evaluated
#print axioms sound
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
