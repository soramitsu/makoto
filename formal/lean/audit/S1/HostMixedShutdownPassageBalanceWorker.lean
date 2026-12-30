import HostMixedShutdownPassageBalanceRows

/-! A worker's atomic turn transfers one unit from the
    pending list to the shared counter. Only a worker which
    has already contributed can perform the final notice. -/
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

theorem Account.workerTurn (h : Account m s total) (law : PoolCounter.Law m)
    (lo : 2 ≤ i) (live : s.tasks.read i = some (.live 14 v))
    (fire : Tasks.Fire m s i 14 (m.dispatch v) (.running t)) : Account m t total := by
  obtain ⟨due,count,workers,cell,eq⟩ := h
  have job := workers.active i lo _ live
  have next := PoolCounter.advance (law.allowed v) law.add fire cell
  generalize owed : decide (i ∈ due) = flag at job
  cases job with
  | next go later =>
    rw [go] at fire next
    cases fire
    rw [← owed] at later
    exact ⟨_,count,workers.localStep later,next,eq⟩
  | lock go later =>
    rw [go] at fire next
    cases fire with
    | @withLock _ _ d old oracle write result _ ran =>
      have step := later _ _ _ _ ran
      rw [← owed] at step
      have kept := workers.localStep step
      exact ⟨due,count,kept.same (by intros; rfl),next,eq⟩
  | add go later =>
    have mem := of_decide_eq_true owed
    have pos : 0 < due.length := List.length_pos_of_mem mem
    have valid : PoolCounter.Valid s := ⟨count,cell⟩
    obtain ⟨x,stored,range⟩ := valid.cell
    rw [go] at fire next
    have state := Tasks.State.running.inj ((EchoCounter.transition law.add stored).mp fire)
    subst t
    refine ⟨_,count+1,workers.increment (i := i) (later x range) rfl,next,?_⟩
    rw [List.length_erase_of_mem mem]
    omega
  | signal bad => rw [bad] at fire; cases fire

theorem Account.notice (h : Account m j.pool total) (paid : Signal.Paid p worker j.pool xs)
    (sent : Signal.notify p worker m j i = some u) : Account m u.pool total := by
  have notice := Signal.signalled sent
  obtain ⟨v,_,_,_,live,_⟩ := notice.issued
  have lo : 2 ≤ i := by
    have pos := (paid.rows.active live).1
    have ne := notice.worker
    omega
  obtain ⟨due,count,workers,cell,eq⟩ := h
  have failed : m.dispatch v = .fault .invalid := by
    simp only [Signal.notify,live,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
    obtain ⟨_,_,sent⟩ := sent
    split at sent <;> try contradiction
    assumption
  have off : i ∉ due := of_decide_eq_false ((workers.active i lo v live).paid failed)
  rw [notice.after]
  refine ⟨due,count,⟨workers.unique,?_,?_⟩,⟨cell.fresh,cell.value⟩,eq⟩
  · intro a mem
    have ne : a ≠ i := by intro same; subst a; contradiction
    obtain ⟨pos,w,slot⟩ := workers.owns _ mem
    exact ⟨pos,w,by simp [Signal.done,Tasks.Table.put,ne,slot]⟩
  intro a pos w slot
  by_cases same : a = i
  · simp [Signal.done,Tasks.Table.put,same] at slot
  exact workers.active a pos w (by simpa [Signal.done,Tasks.Table.put,same] using slot)

#print axioms Account.workerTurn
#print axioms Account.notice
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
