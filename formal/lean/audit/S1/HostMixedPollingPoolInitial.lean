import HostMixedPollingPoolPreserve

/-! Both initial entry modes install the counter at zero. Initial
    retries and the first successful read leave that cell intact.
    Only the denied fork charges the first increment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
namespace Polling

variable {p : Schema.Program} {f : Func} {m : Mutex.Machine}
    {t r s : Mutex.Table} {v u w child a : Mutex.Start} {st : PoolState emptyObs}
    {i tag : Nat} {act : Mutex.Act}

variable {fd : Int} {cap total : Nat} {body : Raw.Block} {l : Raw.Loop}
    {d : Again.Increment} {k : Option Tasks.TaskId → Mutex.Start}

variable {n minimum slice level : Nat} {worker b : Raw.Budget}
    {o : Heap.Oracle} {service : HostBox.Request emptyObs}

namespace PoolCounter
open Listener.Configured
open Mutex.Accept.Continuous.Duration

theorem initial (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) :
    Rounds.Counter (launch v j body) 0 :=
  ⟨by exact Nat.lt_succ_self 2,rfl⟩

theorem resumed (h : Rounds.Counter t n) (w : Mutex.Start) :
    Rounds.Counter (t.resume 1 10 w) n := ⟨h.fresh,h.value⟩

theorem first (h : Rounds.Counter t 0)
    (chain : Response.Retry p level minimum slice t a n s v) (w u : Mutex.Start) (out : Outcome) :
    let r := s.resume 1 10 w
    Rounds.Counter (out.denial r u) 1 ∧ Rounds.Counter (out.grant r u) 0 := by
  intro r
  have same : r.cells = t.cells := chain.charged.2.1
  have start : Rounds.Counter r 0 :=
    ⟨by rw [same];exact h.fresh,by rw [same];exact h.value⟩
  have after := Again.afterIncrement (r := FirstPair.declined r u out.child out.no)
    (d := out.payment) (x := 0) (i := 1) (t := 10)
  exact ⟨⟨start.fresh,after.2.1⟩,⟨start.fresh,start.value⟩⟩

theorem Valid.grant (h : Valid s) (u child w : Mutex.Start) :
    Valid (FirstPair.admitted s u child w) :=
  h.same rfl

theorem Valid.refusal (h : Valid s) (u child w : Mutex.Start) :
    Valid (FirstPair.declined s u child w) :=
  h.same rfl

theorem Valid.charged (h : Valid s) (law : Law m) {y : Int} (cell : CounterAt s y)
    (d : Again.Increment) (w : Mutex.Start) :
    Valid ((FirstPair.raised s d y).resume 1 10 w) := by
  have hit : Tasks.Fire m s 1 10 (.atomic 2 3 (EchoCounter.op .failed d.resume))
      (.running (FirstPair.raised s d y)) := (Again.incremented law.add cell.1).mpr rfl
  have allowed : Allowed (.atomic 2 3 (EchoCounter.op .failed d.resume)) :=
    .inl ⟨rfl,rfl,_,rfl⟩
  obtain ⟨n,count⟩ := h
  exact ⟨n + 1,resumed (advance allowed law.add hit count) w⟩

#print axioms initial
#print axioms resumed
#print axioms first
#print axioms Valid.grant
#print axioms Valid.refusal
#print axioms Valid.charged
end PoolCounter
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
