import HostTypedSharedSole

/-! Distinguish live pools still in the single-task publication
    sequence from those after both cells were issued. A refused
    publication never reaches a worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace SharedFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


open Offset.Alone
open Passage.Frontier.ListenerSteps (initialCell)
variable {obs : Machine.Obs} {req : HostBox.Request emptyObs}
    {s : Pool obs} {bs : List UInt8}

def Phase (s : Pool obs) :=
  (∀ i, i ≠ 1 → s.tasks.read i = none) ∨
    ∃ rx tx n, Reading s.cells rx tx n

def Held (base : Driver obs) (x : Node obs) :=
  Timeline base x ∧ ∀ r, Tasks.Reachable base (Tasks.initial 10 x) (.running r) →
    Phase r ∧ ∀ t, Tasks.Reachable base (.running r) (.running t) → Grows r.cells t.cells

theorem launch {body : Raw.Block} {job : Constructor.Request}
    (cell : job.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩) :
    Reading (Counter.launch v job body).cells 0 0 0 := by
  have count := PoolCounter.initial v job body
  refine ⟨?_,by decide,count.value,count.fresh⟩
  simp [Counter.launch,Tasks.Table.empty,Tasks.Table.push,Tasks.Table.put,cell]

theorem published {body : Raw.Block} {job : Constructor.Request} {fd : Int} {cap : Nat}
    (setup : Publication.Prefix p req service level minimum slice worker v job body fd cap)
    (cell : job.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (run : Tasks.Reachable
      (Workers.Frames.system p service level minimum slice worker req.budget req.oracle)
      (Tasks.initial 10 v) (.running t)) : Phase t := by
  have first := setup.path
  dsimp only at first
  split at first
  · rcases chain (level := level) (minimum := minimum) (slice := slice)
        installed first run with ⟨_,only⟩ | tail
    · exact .inl only.2
    obtain ⟨x,y,n,now,_⟩ := grows installed PoolCounter.resuming tail _ _ _
      (launch (v := v) (body := body) cell)
    exact .inr ⟨x,y,n,now⟩
  obtain ⟨_,only⟩ := refused (level := level) (minimum := minimum) (slice := slice)
    installed first run
  exact .inl only.2

theorem handoff (source : echo bs = some p) (words : ListenerFrames.check p = true)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth) (hit : Dispatch.start p req = .handoff v) :
    Held (Workers.Frames.system p service req.budget.depth minimum slice worker req.budget req.oracle) v := by
  obtain ⟨_,read,_,front,_⟩ := Publication.handoff (minimum := minimum)
    source ok id args depth same hit
  have cell := initialCell source ok id args depth hit _ read
  refine ⟨timeline words,fun t run => ⟨published front cell run,?_⟩⟩
  intro u later
  exact grows installed PoolCounter.resuming later

#print axioms launch
#print axioms published
#print axioms handoff
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
