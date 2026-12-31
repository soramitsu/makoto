import DataArithmeticVerified
import DataCarrierPacket

/-! Keep the equation solver as the first alternative. The new
    method can only remove rows from the original indexed work list. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Carriers.Live

def method (fuel rounds : Nat) : Method where
  solve p c := settled p fuel c || extended rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with prior | additional
    · exact justified facts prior
    exact Receipts.asDuty.mp (verified additional)

variable {p : Schema.Program} {t : Packet} {c : Claim} {i fuel rounds : Nat}

theorem retained (ok : settled p fuel c = true) :
    (method fuel rounds).solve p c = true := Bool.or_eq_true_iff.mpr (.inl ok)

theorem refines (left : (c,i) ∈ work (method fuel rounds) p t) :
    (c,i) ∈ work (equations fuel) p t := by
  obtain ⟨position,miss⟩ := originalIndex.mp left
  refine originalIndex.mpr ⟨position,Bool.eq_false_iff.mpr ?_⟩
  intro old
  have kept := retained (p := p) (fuel := fuel) (rounds := rounds) (c := weaken c) old
  rw [miss] at kept
  contradiction

#print axioms retained
#print axioms refines
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
