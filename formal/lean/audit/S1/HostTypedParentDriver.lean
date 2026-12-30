import HostTypedParentShutdown
import HostTypedParentFire

/-! Park responses restore slot 48. Both continuations independently
    check a nonempty Core path, hence even the first successor store
    already satisfies typing. -/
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


open Listener.Positive (codes)

theorem shaped (hit : runPathAt b p f (i::xs) q = some u) : Shape p u := by
  rw [runPathAt] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,hit⟩ := hit
  split at hit <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at hit
  obtain ⟨_,⟨⟨shape,_⟩,_⟩,_,_,rest⟩ := hit
  exact (path rest).typed shape

theorem awake {x : Raw.Full.Value} (reply : Listener.Positive.awake p b q x = some u) :
    Same p q u := by
  have proof := Listener.Positive.retried reply
  obtain ⟨f,c,_,sw,_,run⟩ := proof.trace
  have free : x.owners = [] := by
    rcases proof.code with rfl | rfl <;>
      simp [codes,number,Raw.Full.Value.owners,Raw.Full.Kind.owns]
  refine ⟨(path run).stock,(path run).books.trans ?_,fun _ => shaped run⟩
  exact List.Perm.of_eq (written (s := q.data.host.calls) sw.free.1 free)

theorem receive : Good p q (Interrupt.receive p b q) := by
  unfold Interrupt.receive Interrupt.checked
  cases yes : Listener.Positive.awake p b q codes.ok with
  | none => trivial
  | some v =>
    cases no : Listener.Positive.awake p b q codes.cancelled with
    | none => trivial
    | some w =>
      intro x _
      unfold Interrupt.choose
      split
      · exact awake yes
      exact awake no

theorem interrupt (h : Good p q (m.dispatch q)) :
    Good p q ((Interrupt.driver p level minimum slice worker m).dispatch q) := by
  simp only [Interrupt.driver,Interrupt.action]
  split
  · exact receive
  rcases Signal.checked p worker m q with same | ⟨_,result,_⟩
  · rw [show Signal.action p worker q (m.dispatch q) = m.dispatch q from same]
    exact h
  rw [show Signal.action p worker q (m.dispatch q) = .ret Raw.Full.unit from result]
  trivial

theorem source (ok : check p = true) :
    Good p q ((Workers.Frames.system p service level minimum slice worker caller o).dispatch q) := by
  apply interrupt
  apply machine
  apply resuming ok
  exact renew ok

theorem scheduled (ok : check p = true)
    (ran : Tasks.Reachable (Workers.Frames.system p service level minimum slice worker caller o)
      (Tasks.initial 10 q) (.running t)) : Cells t ∧ Row p q t :=
  reached rfl (fun _ => source ok) ran

#print axioms shaped
#print axioms awake
#print axioms receive
#print axioms interrupt
#print axioms source
#print axioms scheduled
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
