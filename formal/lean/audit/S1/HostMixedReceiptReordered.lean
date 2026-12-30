import HostMixedReceiptSchedule

/-! Try the first-use length projection first. The prior projection
    remains available, including for all non-direct certificates.
    This disjunction never discards an earlier verified receipt. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Order

open NativeProof EvidenceReplay

def joined : Additional where
  check raw g := Agreement.joined.check raw g || direct raw (dutyOf g)
  sound := by
    intro raw g yes
    rcases (Bool.or_eq_true _ _).mp yes with old | hit
    · exact Agreement.joined.sound old
    intro p m
    letI : Meaning := m
    exact asDuty.mp (certified hit)

def run (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  direct raw (dutyOf g) || Agreement.run raw g

theorem agrees (rows : List Bytes) (ls : List Ukehi.Line) (i : Nat) {raw : Bytes}
    {k : Ukehi.Label} {g : Ukehi.Claim}
    (row : rows[i]? = some raw) (line : ls[i]? = some (k,g)) :
    run raw g = joined.accepts rows ls i := by
  rw [run,Bool.or_comm,Agreement.agrees rows ls i row line]
  simp only [Additional.accepts,joined,row,line,Bool.or_assoc]

theorem retained {rows : List Bytes} {ls : List Ukehi.Line} {i : Nat}
    (old : Agreement.joined.accepts rows ls i = true) : joined.accepts rows ls i = true := by
  simp only [Additional.accepts,Bool.or_eq_true] at old
  rcases old with keep | pass
  · exact joined.retained keep
  simp only [Additional.accepts,joined,Bool.or_eq_true]
  right
  split at pass <;> try contradiction
  simp [pass]

end Receipts.Order

#print axioms Receipts.Order.joined
#print axioms Receipts.Order.agrees
#print axioms Receipts.Order.retained
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
