import HostMixedShutdownGuardsRoute
import HostMixedShutdownWorkerEvaluate

/-! Once the guarded data path reaches the atomic increment,
    only the existing terminal check is needed. This theorem
    does not assume a successful worker evaluation. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {q z w : Mutex.Start} {g frame sender : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {sp : Span}
    {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {store : Full.Store}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {ns : List Nat} {e : Continuous.Counter}

theorem Ready.evaluate (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (hit : route p f b n ns s w = some e)
    (done : Continuous.Terminal.check p b y e = true) :
    Workers.evaluate p b y w = true := by
  apply Workers.evaluated.mpr
  refine ⟨ns.length,?_⟩
  simp [Workers.accepts,ready.longest slot hit,done]

theorem workerEvaluation [Meaning] (ok : checked p = true)
    (issued : Continuous.Duration.SharedEntry.Prefix p f g decl body worker x y z q w)
    (slot : p.fns[7]? = some g)
    (hit : route p g worker n ns active w = some e)
    (done : Continuous.Terminal.check p worker y e = true) :
    Workers.evaluate p worker y w = true :=
  (activation ok issued).evaluate slot hit done

#print axioms Ready.evaluate
#print axioms workerEvaluation
end Makoto.S1.Raw.EchoBudget.Guards
