import HostTypedParentWorker

/-! The retry and refusal arms read the current shared word, either
    into an unused slot or over a previously observed word. -/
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


variable {d : Again.Increment} {task : Post.Task} {s : Cycle.Stamp}

theorem charge (ok : check p = true) (prior : Same p q d.here)
    (blank : EchoCounter.writable (store d.here) 42) :
    Good p q (.atomic 2 3 (EchoCounter.op .failed d.resume)) := by
  apply atomic
  intro x live
  exact prior.trans (save (i := 42) (slot ok (by decide)) blank live)

theorem copy (hit : Again.nextCopy p b q = some u) : Same p q u := by
  obtain ⟨_,_,path⟩ := (Again.arrival hit).moved
  exact moved path

theorem release (step : Again.release p q = some (task,u)) : Same p q u := by
  simp only [Again.release,Post.extraPart,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,_,_,_,_,rfl⟩,_,_,rfl,rfl⟩ := step
  exact same rfl

theorem launch (step : Cycle.launch p b q = some (s,u,w)) :
    Good p q (.spawn 14 w (Mutex.Accept.back u)) := by
  exact fun _ => same (Cycle.launched step).unchanged.1

theorem again (ok : check p = true)
    (step : Again.attempt p b q = some act) : Good p q act := by
  simp only [Again.attempt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at step
  obtain ⟨_,_,hit⟩ := step
  split at hit
  · simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨⟨j,v⟩,done,rest⟩ := hit
    have ready := release done
    cases j <;> simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
    · obtain ⟨_,count,rfl⟩ := rest
      have prior := ready.trans (moved (Again.due count).closed)
      apply charge ok prior
      exact ⟨_,beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Again.due count).free).1,
        by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
    obtain ⟨_,ran,rfl⟩ := rest
    exact ready.trans (copy ran)
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,_,ran,rfl⟩ := hit
  exact copy ran

theorem extension (ok : check p = true)
    (step : Cycle.extra p b q = some act) : Good p q act := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp step
  dsimp only at hit
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,ran,rfl⟩ := hit
    exact launch ran
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,ran,rfl⟩ := hit
    exact same (Cycle.consumed ran).same
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,_,ran,rfl⟩ := hit
    exact copy ran
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp hit
  split at last
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
    obtain ⟨_,ran,rfl⟩ := last
    exact copy ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
  obtain ⟨_,_,_,ran,rfl⟩ := last
  have chargeable := Cycle.charged ran
  apply charge ok (moved chargeable.closed)
  rcases chargeable.writable.2.2.2 with blank | ⟨x,_,word,_⟩
  · exact ⟨_,blank.1,by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
  exact ⟨_,word,EchoCounter.wordFree x⟩

theorem convert (step : Relay.Entry.Socket.convert p q = some u) :
    Same p q u := by
  simp only [Relay.Entry.Socket.convert,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,hit⟩ := step
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  all_goals
    simp only [Option.bind_some,Post.initialPart,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hit
    exact same rfl

theorem prepare {src : HostSpawn.Request}
    (step : Mutex.Accept.prepare p o q = some (u,src)) : Same p q u := by
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,seen,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := step
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,route,_,_,_,_,rfl⟩ := seen
  exact same (visited route).2.1

theorem offer
    (step : Relay.Entry.Socket.offer p o q = some (u,w)) :
    Good p q (.spawn 14 w (Mutex.Accept.back u)) := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,prep,_,_,_,rfl,rfl⟩ := step
  intro _
  exact (prepare prep).trans (same rfl)

theorem parent :
    Good p q (Relay.Entry.Socket.action p o b q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split
      · exact workerEnter ‹_›
      trivial
    exact workerRound
  split
  · trivial
  split
  · cases hit : Relay.Entry.Socket.convert p q with
    | none => trivial
    | some u => exact convert hit
  unfold Mutex.Accept.dispatch
  cases hit : Relay.Entry.Socket.offer p o q with
  | none => trivial
  | some pair =>
    obtain ⟨u,w⟩ := pair
    exact offer hit

theorem repeatAction (ok : check p = true) :
    Good p q ((Again.system p o b worker).dispatch q) := by
  by_cases limited : Relay.Entry.Socket.action p o worker q = .fault .limit
  · simp only [Again.system,Again.resume,limited]
    cases hit : Again.attempt p b q with
    | none => trivial
    | some a => exact again ok hit
  rw [Again.same limited]
  exact parent

theorem cycle (ok : check p = true) : Good p q ((Cycle.driver p o b worker).dispatch q) := by
  cases hit : Cycle.extra p b q with
  | none =>
    rw [Cycle.still hit]
    exact repeatAction ok
  | some a =>
    rw [Cycle.taken hit]
    exact extension ok hit


#print axioms prepare
#print axioms offer
#print axioms parent
#print axioms repeatAction
#print axioms cycle
#print axioms charge
#print axioms copy
#print axioms release
#print axioms launch
#print axioms again
#print axioms extension
#print axioms convert
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
