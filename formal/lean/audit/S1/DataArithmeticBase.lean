import DataEquationGenerated
import DataStreamRangePacket
import DataScalarReplay

/-! Recheck the scalar and conditional range rules on an arbitrary
    regenerated obligation, with no receipt or transcript evidence. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def check (rounds : Nat) (g : Obligation) : Bool :=
  ScalarReplay.check g || Ranges.solves rounds (.obligation g)

variable {p : Schema.Program} {g : Obligation} {rounds : Nat}

theorem valid [Meaning] (ok : check rounds g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with closed | bounded
  · exact ScalarReplay.valid closed
  rcases Bool.or_eq_true_iff.mp bounded with control | path
  · exact Calls.Series.Control.proof (x := .obligation g) control
  exact Ranges.valid path

#print axioms valid
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
