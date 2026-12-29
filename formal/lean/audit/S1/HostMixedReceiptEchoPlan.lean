import HostMixedReceiptContextPlan
import HostMixedReceiptEchoLoops

/-! Check the concrete Echo goal against its own decoded specification
    rules. The common contextual reader also requires canonical bytes,
    a matching selector and successful replay on every projected branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.EchoPlan

def select (p : Schema.Program) (g : Obligation) : Option Obligation :=
  (calls g <|> loops g).filter fun _ => Grounded.echo p g

theorem selected [m : Meaning] {p : Schema.Program} {g h : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (made : select p g = some h) : g.Valid p := by
  exact Grounded.echoChecked eqs (Option.filter_eq_some_iff.mp made).2

def joined := ContextPlan.attach select selected

end Receipts.EchoPlan

#print axioms Receipts.EchoPlan.selected
#print axioms Receipts.EchoPlan.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
