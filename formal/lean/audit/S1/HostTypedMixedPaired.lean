import HostTypedMixedRuns
import HostTypedMixedTotal
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {left right : Ofuda.Header}
    {m : Meaning} {i : Nat} {f : Func} {code : Raw.Block}
    {args : List Raw.Full.Value}


theorem scheduledRuns
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (pass : Typed.noTimers p = true) :
    p.entry = some fid ∧ Generated.AllGoals p t ∧ Typed.Runs bs p ids ∧
    (ids = [] ∨ ids = [10]) ∧ ∀ policy floor, Typed.Mixed.Certified (@Typed.MixedReplay) bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) := by
  obtain ⟨entry,goals,outside,which,all⟩ := mixedScheduled Typed.realizes ok
  exact ⟨entry,goals,Typed.checkedRuns pass outside,which,all⟩

/-- No success or scheduler witness is required as input. -/
theorem scheduledTotal (pass : Typed.noTimers p = true)
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (eqs : Goal.Follows p m) (idx : p.fns[i]? = some f) (body : f.body = some code)
    (total : f.mayDiverge = false) (good : Static.Admissible p f args)
    (pre : @Requires m p f args) (next : Nat) (input : Calls.Oracle) :
    ∃ d s, ∀ b : Raw.Budget, d ≤ b.depth → s ≤ b.steps →
      ∀ (obs : Machine.Obs) w fuel, 10 * b.steps + 4 ≤ fuel →
      ∀ oracle (tape : Machine.Tape obs), @Typed.Returned obs m bs p
        (HostReserve.VC.actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f := by
  obtain ⟨d,s,done⟩ := mixedTotal Typed.realizes ok eqs idx body total good pre next input
  letI : Meaning := m
  exact ⟨d,s,fun b deep long obs w fuel room oracle tape =>
    Typed.finishedHost pass (done b deep long obs w fuel room oracle tape)⟩

#print axioms scheduledRuns
#print axioms scheduledTotal
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
