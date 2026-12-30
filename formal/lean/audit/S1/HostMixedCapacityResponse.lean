import HostMixedCapacityDuties

/-! Only an error returns to the loop header. An accepted
    descriptor advances to the shared copy site. Both states
    leave the constructor and task_current handlers idle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Response
open Listener.Configured (time received)
variable {v w c : Mutex.Start} {flag : Bool} {status : Int} {d : Mutex.Machine}
    {s : Mutex.Table} {i : Nat}

theorem away (other : Raw.Full.place Raw.machine a.ctrl.live.stack ≠ 25) :
    openAt p level a = none := by
  cases hit : openAt p level a with
  | none => rfl
  | some v =>
    simp only [openAt,Listener.Positive.setup,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,_,_,_,_,_,first,_⟩ := hit
    rw [Listener.Positive.steps] at first
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at first
    obtain ⟨_,_,_,one,_⟩ := first
    rw [runPathAt] at one
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,beq_iff_eq] at one
    exact False.elim (other one.choose_spec.1.1.1)

theorem copyAway (copy : sharedCopy a = true) :
    Raw.Full.place Raw.machine a.ctrl.live.stack ≠ 25 := by
  unfold sharedCopy at copy
  split at copy <;> try contradiction
  rename_i w rest stack
  simp only [Raw.Full.place,stack]
  cases fetch : Raw.machine.fetch w with
  | none => simp [fetch] at copy
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    rw [fetch] at copy
    simp only [Option.any_some,EchoShared.instruction] at copy
    split at copy <;> try contradiction
    all_goals simp_all [Option.bind_eq_some_iff]

structure Waiting (p : Schema.Program) (level : Nat) (a : Mutex.Start) : Prop where
  current : Constructor.current a = none
  ordinary : sharedCopy a = false
  outside : openAt p level a = none
  late : 38 ≤ a.ctrl.ticks

theorem another (late : 38 ≤ a.ctrl.ticks)
    (hit : Listener.Configured.receive p b a = some (true,v,status)) :
    Waiting p level v ∧ status < 0 := by
  have read := received hit
  have ticks := read.time.1
  obtain ⟨_,neg,head⟩ := Listener.answer read.status
  refine ⟨⟨?_,?_,?_,by omega⟩,neg⟩
  all_goals
    unfold Listener.header at head
    split at head <;> try contradiction
    rename_i l w stack
  · simp [Constructor.current,stack]
  · simp [sharedCopy,stack]
  · apply away
    simp [Raw.Full.place,stack,(beq_iff_eq.mp (Bool.and_eq_true_iff.mp head).1)]

theorem socket (late : 38 ≤ a.ctrl.ticks)
    (hit : Listener.Configured.receive p b a = some (false,v,status)) :
    38 ≤ v.ctrl.ticks ∧ sharedCopy v = true ∧ 0 < status := by
  have read := received hit
  have ticks := read.time.1
  obtain ⟨_,pos,copy⟩ := Listener.answer read.status
  exact ⟨by omega,copy,pos⟩

#print axioms away
#print axioms copyAway
#print axioms another
#print axioms socket
end Response
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
