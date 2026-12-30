import HostMixedShutdownPassagePlan

/-! The grant spends two listener turns after the accept. Refusal
    spends four, including close and atomic fetch-add at the old
    word present when the parent runs. Both restore the same count. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {status : Int}

theorem forkPC (openFork : WaitingFork p f body l fd cap total v status)
    (ops : Tail f l hi lo) : Again.atPC v = 50 := by
  obtain ⟨_,read⟩ := ops.shared
  unfold Again.atPC
  rw [openFork.ctrl]
  simp [Capacity.cursor,Raw.Full.place,Raw.machine,Raw.advance,read]

theorem Source.launch (src : Source p f body l worker slice)
    (fork : WaitingFork p f body l fd cap total v status) (spare : Spare v)
    (fresh : LateSlots f v) (late : 38 ≤ v.ctrl.ticks)
    (grant : enough fd cap n total v.data.host.tape = true)
    (refuse : enough fd cap n total (Machine.tail v.data.host.tape) = true)
    (later : ∀ w, Polling.Ready p f body l fd cap total w →
      enough fd cap n total w.data.host.tape = true →
      RouteBound p (PoolCounter.installed p service level minimum slice worker caller o) w (5*n+1)) :
    RouteBound p (PoolCounter.installed p service level minimum slice worker caller o) v (5*n+5) := by
  let base := Clock.renew p service minimum slice worker
  let m := PoolCounter.installed p service level minimum slice worker caller o
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨hi,lo,ops⟩ := src.operations
  have wide := src.wide
  obtain ⟨child,hit,back⟩ := fork.returnsAt layout src.loop ops src.supported src.close spare late
    src.space (by omega : 5 ≤ slice) level minimum base caller o
  have ret := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp src.supported).1).1
  have checked := (Bool.and_eq_true_iff.mp ret).1
  have read := fork.source layout src.loop ret
  have room : 4 ≤ slice := by omega
  have paid := (sent hit).elapsed
  have start : m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)) :=
    back.launch
  refine .launch (by rw [forkPC fork ops];decide) start ?_
  intro id
  cases id with
  | some id =>
    obtain ⟨w,step,res⟩ := Listener.Configured.Reply.scheduled hit checked read fork.free room (some id)
      level minimum base caller o
    obtain ⟨next,free⟩ := fork.granted layout src.loop ret spare hit res
    have time := res.paid
    have after : Polling.Ready p f body l fd cap total w :=
      ⟨⟨next,free,by omega⟩,fresh.granted hit res⟩
    have tape : w.data = v.data := res.state.trans (sent hit).memory
    refine .localStep (show Again.atPC _ ≠ 72 from fun eq => ?_) step
      ((later w after (by rw [tape];exact grant)).extend (by omega))
    exact (by decide : 55 ≠ 72) (res.site.symm.trans eq)
  | none =>
    have dest : Refusal.slots f = true := by
      have close := src.close
      simp only [closing,layout.fn,Option.any_some,Bool.and_eq_true] at close
      exact close.2.2
    obtain ⟨a,d,step,res,charge,call,rejoin⟩ := Refusal.completed hit checked read fork.free
      (fork.inspect src.close spare) dest room level minimum base caller o
    refine .localStep (fun eq => (by decide : 55 ≠ 72) (res.site.symm.trans eq)) step
      (.add (fun eq => (by decide : 61 ≠ 72) (res.refused.1.symm.trans eq)) charge ?_)
    intro y bound
    obtain ⟨w,next,last,time,_,tape,_⟩ := rejoin y bound
    obtain ⟨header,free⟩ := fork.declined layout src.loop ret src.close spare hit res call last bound
    have after : Polling.Ready p f body l fd cap total w :=
      ⟨⟨header,free,by omega⟩,fresh.declined hit res call last⟩
    refine .localStep (fun eq => (by decide : 64 ≠ 72) (call.next.symm.trans eq)) next
      (later w after (by rw [tape]; exact refuse))

#print axioms forkPC
#print axioms Source.launch
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
