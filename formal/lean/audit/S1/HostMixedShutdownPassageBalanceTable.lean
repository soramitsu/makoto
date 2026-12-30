import HostMixedShutdownPassageBalanceWorker

/-! Scheduler updates to the accounting equation. A successful
    spawn registers a pending unit. A failed spawn contributes
    only at its explicit atomic charge. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

theorem Account.other (h : Account m j.pool total) (origin : Signal.Origins p worker m)
    (law : PoolCounter.Law m) (paid : Signal.Paid p worker j.pool xs)
    (hit : Signal.step p worker b m j k = some u) (off : Signal.slot k ≠ 1) :
    Account m u.pool total := by
  cases k with
  | select i yes =>
    obtain ⟨_,_,_,live,_,fire⟩ := Signal.ordinary origin hit
    obtain ⟨pos,_,_,tag⟩ := paid.rows.active live
    change i ≠ 1 at off
    cases tag off
    exact h.workerTurn law (by omega) live fire
  | signal => exact h.notice paid hit
  | park | wake => exact (off rfl).elim

theorem Account.parent (h : Account m s total)
    (same : ∀ i, 2 ≤ i → t.tasks.read i = s.tasks.read i)
    (cells : ∀ n, Rounds.Counter s n → Rounds.Counter t n) :
    Account m t total := by
  obtain ⟨_,_,workers,counter,eq⟩ := h
  exact ⟨_,_,workers.same same,cells _ counter,eq⟩

theorem Account.resume (h : Account m s total) (v : Mutex.Start) :
    Account m (s.resume 1 10 v) total := by
  refine h.parent ?_ (fun _ r => ⟨r.fresh,r.value⟩)
  intro i lo
  simp [Tasks.Pool.resume,Tasks.Table.put,show i ≠ 1 by omega]

theorem Account.spawn (h : Account m s total) (paid : Signal.Paid p worker s xs)
    (job : Job m child true) (w : Mutex.Start) :
    Account m {s with tasks := (s.resume 1 10 w).tasks.push (.live 14 child)} (total+1) := by
  obtain ⟨due,count,workers,cell,eq⟩ := h
  refine ⟨_,count,workers.spawn paid ?_ ?_ job,⟨cell.fresh,cell.value⟩,?_⟩
  · simp [Tasks.Pool.resume,Tasks.Table.put,Tasks.Table.push]
  · intro i lo notLast
    simp [Tasks.Pool.resume,Tasks.Table.put,Tasks.Table.push,notLast,show i ≠ 1 by omega]
  rw [List.length_cons,← Nat.add_assoc,eq]

theorem Account.increment {d : Again.Increment} (h : Account m s total)
    (law : PoolCounter.Law m)
    (cell : s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩) :
    Account m (EchoCounter.after s 1 10 2 3 .failed d.resume x) (total+1) := by
  obtain ⟨due,count,workers,counter,eq⟩ := h
  let act := EchoCounter.op .failed d.resume
  have allowed : PoolCounter.Allowed (.atomic 2 3 act) := .inl ⟨rfl,rfl,_,rfl⟩
  have fire : Tasks.Fire m s 1 10 (.atomic 2 3 act)
      (.running (EchoCounter.after s 1 10 2 3 .failed d.resume x)) :=
    (EchoCounter.transition law.add cell).mpr rfl
  have changed := PoolCounter.advance allowed law.add fire counter
  refine ⟨due,count+1,workers.same ?_,changed,by omega⟩
  intro i lo
  simp [EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,
    show i ≠ 1 by omega]

#print axioms Account.other
#print axioms Account.parent
#print axioms Account.resume
#print axioms Account.spawn
#print axioms Account.increment
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
