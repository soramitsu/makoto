import HostTypedParentRenew

/-! Listener setup, receive, worker launch and shutdown. Keep separate
    the write performed by task-current, the old atomic word and
    the wake-up reply installed by a successful park. -/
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
namespace ListenerFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


open Listener

theorem current (h : Positive.Current p b v w) : Same p v w := by
  have blank : EchoCounter.writable (store v) 20 :=
    ⟨_,beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.free).1,
       by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
  have result := Option.some.inj (h.assign.symm.trans
    (EchoCounter.installed blank (EchoCounter.wordLive 1)).1)
  refine ⟨?_,?_,fun _ => h.valid⟩
  · rw [h.moved]
    rfl
  rw [h.moved,result]
  exact List.Perm.of_eq (written (s := v.data.host.calls) blank (EchoCounter.wordFree 1))

theorem setup (h : Positive.Entry p level q u) : Same p q u := by
  obtain ⟨_,_,_,_,first,step,last⟩ := h.trace
  exact (path first).trans ((current step).trans (path last))

theorem configured (base : Good p q (m.dispatch q)) :
    Good p q ((Configured.install p level minimum slice worker m).dispatch q) := by
  simp only [Configured.install]
  split
  next opened =>
    split
    · exact setup (Configured.setup opened).2.2
    trivial
  simp only [Configured.service]
  split
  · exact base
  split
  next hit =>
    obtain ⟨_,_,_,run⟩ := (Configured.received hit).path
    exact path run
  split
  next hit => exact fun _ => same (Configured.sent hit).memory
  exact base

theorem restore (ok : check p = true) (step : Configured.restore p b q = some act) :
    Good p q act := by
  cases Configured.restored step with
  | answer ran => exact same ran.kept
  | failure _ paid =>
    apply charge ok (moved paid.closed)
    rcases paid.writable.2.2.2 with blank | ⟨x,_,word,_⟩
    · exact ⟨_,blank.1,by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
    exact ⟨_,word,EchoCounter.wordFree x⟩
  | loop _ run => exact moved run

theorem shutdown (ok : check p = true) (hit : Configured.shutdown p b q = some act) :
    Good p q act := by
  cases Configured.stopping hit with
  | close step =>
    obtain ⟨_,_,_,_,start,_,_,close,finish⟩ := step.path
    exact (path start).trans ((path close).trans (path finish))
  | poll load =>
    rw [load.result]
    apply atomic
    intro x live
    exact save (i := 46) (slot ok (by decide)) (Positive.writable load.writable.1).1 live
  | test step =>
    obtain ⟨_,_,run⟩ := step.path
    exact path run
  | ret _ => trivial

theorem resuming (ok : check p = true) (base : Good p q (m.dispatch q)) :
    Good p q ((OptionStep.route p level minimum slice worker m .resuming).dispatch q) := by
  have enabled : Good p q ((Duration.enable p worker m).dispatch q) := by
    rcases Duration.possible q p worker m with old | ⟨_,w,step,activated⟩
    · rw [old]
      exact base
    rw [step]
    exact entered activated.replay
  have restored : Good p q ((Configured.repeatAt p level minimum slice
      (Duration.enable p worker m)).dispatch q) := by
    simp only [Configured.repeatAt]
    cases hit : Configured.restore p (Configured.time level minimum slice q) q with
    | none => exact enabled
    | some step => exact restore ok hit
  apply configured
  simp only [OptionStep.returning,Configured.finishAt]
  split
  · cases hit : Configured.shutdown p (Configured.time level minimum slice q) q with
    | none => exact restored
    | some step => exact shutdown ok hit
  exact restored

#print axioms current
#print axioms setup
#print axioms configured
#print axioms restore
#print axioms shutdown
#print axioms resuming
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
