import HostTypedQuotaTable
import HostTypedGroupSource

/-! Preserve every residual task row. If the generated plan has no
    residuals, the public goals alone give the stronger table. The
    same result holds with an independently checked recursion scheme. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Deadlines
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers} {u : Ranked.LexRank.Groups.Scheme}

theorem rows (ok : check bs = some (p,t,ids)) (goals : AllGoals p t)
    (pending : Pending p ids drivers) : Coverage.Deadline.Correct bs p drivers :=
  Coverage.Deadline.correct (accepted.mp ok).1 (((source ok).2.2.2.2 goals drivers).mp pending).1

theorem ordinary (ok : check bs = some (p,t,[])) (goals : AllGoals p t) (d : Drivers) :
    Coverage.Deadline.Correct bs p d := rows ok goals (empty p d)

theorem groups (ok : Groups.check bs u = some (p,t,ids)) (goals : AllGoals p t)
    (pending : Pending p ids drivers) : Coverage.Deadline.Correct bs p drivers :=
  Coverage.Deadline.correct (Groups.accepted.mp ok).1
    (((Groups.source ok).2.2.2.2 goals drivers).mp pending).1

theorem independent (ok : Groups.check bs u = some (p,t,[])) (d : Drivers) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧ generate p = some t ∧
      Goal.Follows p (Ranked.LexRank.Groups.model p u) ∧
      (AllGoals p t → Coverage.Deadline.Correct bs p d) :=
  ⟨(Groups.source ok).1,(Groups.source ok).2.1,(Groups.source ok).2.2.1,
    fun goals => groups ok goals (empty p d)⟩

#print axioms rows
#print axioms ordinary
#print axioms groups
#print axioms independent
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Deadlines
