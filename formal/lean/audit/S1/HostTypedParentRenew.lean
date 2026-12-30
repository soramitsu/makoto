import HostTypedParentCycle

/-! Option handling, admission and clock renewal. Fault and exit
    actions have no parent continuation. -/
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


variable {kind : Tasks.Kind}

theorem choose : Good p q (Mutex.choose p q kind) := by
  unfold Mutex.choose
  split
  next ok => exact same (Offset.unchanged ok)
  all_goals trivial

theorem tail (ok : check p = true) :
    Good p q ((Rounds.workerTail p a worker).dispatch q) := by
  simp only [Rounds.workerTail,Echo.choices]
  split
  · exact choose
  split
  · exact choose
  simp only [Growth.connected]
  split
  next hit =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,steps⟩ := Growth.admitted hit
    exact path steps.checked.1
  simp only [Rounds.service]
  split
  · split
    next hit =>
      have proof := entered (Rounds.provisioned hit).2
      exact ⟨proof.stock,proof.books,proof.typed⟩
    trivial
  exact cycle ok

theorem bound (h : Good p q act) : Good p q (Clock.bound b q n act).action := by
  unfold Clock.bound
  split
  · trivial
  split
  · trivial
  exact h

theorem ordinary (h : Good p q act) : Good p q (Clock.ordinary b q act).action := by
  unfold Clock.ordinary
  split
  · trivial
  · exact bound h
  · exact bound h
  split
  · trivial
  exact h

theorem diagnostic : Good p q (Clock.diagnose p b q kind).action := by
  simp only [Clock.diagnose]
  split
  · split
    · exact bound (act := .fault .invalid) trivial
    · trivial
  trivial

theorem option : Good p q (Clock.option p b q kind).action := by
  unfold Clock.option
  split
  · rename_i z hit
    apply bound
    rcases z with ⟨w,_ | v⟩
    · exact same (Offset.unchanged hit)
    · trivial
  exact diagnostic

theorem classify (h : Good p q act) : Good p q (Clock.classify p b q act).action := by
  unfold Clock.classify
  split
  · exact h
  split
  · trivial
  split
  · exact option
  split
  · exact option
  exact ordinary h

theorem renew (ok : check p = true) :
    Good p q ((Clock.renew p a minimum slice worker).dispatch q) :=
  machine (b := (recap a (Clock.allowedUntil minimum slice q)).budget) (o := a.oracle)
    (m := Clock.checkedTail p (recap a (Clock.allowedUntil minimum slice q)) worker)
    (classify (tail ok))

#print axioms choose
#print axioms tail
#print axioms bound
#print axioms ordinary
#print axioms diagnostic
#print axioms option
#print axioms classify
#print axioms renew
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
