import HostMixedLocalLaunch
import HostMixedPrefixAdaptive

/-! Apply a task specification to the programs and observer bytes
    checked by receipt replay. Keep every unprepared listener state
    and every unmatched input in the remaining obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
open Schema Raw.Full Raw.Full.Goal
open ServiceRows ServiceRows.Discharged.Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

namespace Local
variable {p : Schema.Program} {bs : List UInt8} {worker : Raw.Budget}
    {pick : Profiles.Policy} {minimum extra : Nat}

theorem listener {observer bytes : List UInt8} {d : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (d,p,packet,ls))
    (ready : check p = true) (scope : Answers.inspect p = true) (room : 38 ≤ minimum)
    (paid : 57 ≤ max minimum (38+(extra+1)))
    (localGoals : TasksAt pick bs p minimum (extra+1) worker)
    (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Unseen pick bs p minimum (extra+1) worker steps ∧ OtherReplies pick bs p base steps) ∧
        Ceiling.Front.Adaptive bs p base := by
  obtain ⟨table,_,seen,valid⟩ := Receipts.Listener.checked ok
  exact (remaining seen ready valid scope room paid localGoals prior).trans
    (and_congr (unprepared (Profiles.installed prior) steps)
      (Ceiling.Front.adaptive table.decoded))

#print axioms listener
end Local
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
