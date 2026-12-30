import HostTypedParentAction

/-! No assumption about which task a dispatcher will be offered is
    needed. Prove the fallback worker cases for arbitrary inputs. -/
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


theorem entered (ok : Child.enter p worker q = some w) : Same p q w := by
  unfold Child.enter at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i s input room data
  simp only [Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at ok
  obtain ⟨_,_,_,read,_,_,_,ok⟩ := ok
  obtain ⟨x,y,old⟩ := Workers.Frames.snapshot read
  unfold store at old
  rw [data] at old
  change s = _ at old
  subst s
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,shape,rfl⟩ := ok
  refine ⟨rfl,?_,fun _ => shape⟩
  simp only [Engine.books,Calls.engine,Child.called,data,
    Calls.State.acts,List.flatMap_cons,List.flatMap_nil,Calls.Act.ids,Calls.seenAll]
  simp [Child.scalars,EchoStart.entry,number,Raw.Full.empty,Raw.Full.Value.owners,
    Raw.Full.Kind.owns]

theorem workerEnter (ok : Relay.Entry.Socket.enter p q = some w) : Same p q w := by
  unfold Relay.Entry.Socket.enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,ran,_,_,rfl⟩ := ok
  exact entered ran

theorem workerRun {x y : Config} {a d : Mem}
    (run : Raw.Full.Live Raw.machine Continuous.eng p f b n x a y d) :
    (Continuous.eng.books d).Perm (Continuous.eng.books a) ∧
      (Calls.shape p a.calls = true → Calls.shape p d.calls = true) := by
  induction run with
  | here => exact ⟨.refl _,id⟩
  | more go _ ih =>
    have perm := balanced (Raw.Full.keeps (Machine.lawful emptyObs) go.1)
    rw [go.2.2.2] at perm
    exact ⟨ih.1.trans perm,fun _ => ih.2 go.2.1⟩

theorem locked {d : Continuous.Lock} (ok : Continuous.inspect p b n q = some d) :
    Same p q d.node := by
  obtain ⟨_,_,path⟩ := (Continuous.reached ok).path
  refine ⟨?_,(workerRun path.live).1,(workerRun path.live).2⟩
  simp only [Continuous.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Calls.guarded,Option.pure_def] at ok
  obtain ⟨_,_,_,_,_,_,_,go⟩ := ok
  split at go <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists,Option.some.injEq] at go
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := go
  rfl

theorem observed {d : Continuous.Counter} (ok : Continuous.counter p worker n q = some d) :
    Good p q (.atomic 2 3 (EchoCounter.op .service d.k)) := by
  obtain ⟨close,_,g,_,_,_,_,slot,path,_,_,_,hole,_⟩ := Continuous.located ok
  have actor : d.before.data.host.calls.live.fid = 7 :=
    path.finish.current.symm.trans (Duration.beforeCounter ok).1
  have localOK : EchoClose.layout p g = true := by
    simp only [EchoClose.accepts,slot,Option.any_some,Bool.and_eq_true] at close
    exact close.2.1.1.1.2
  obtain ⟨decl,idx,_,ty⟩ := EchoClose.field localOK (i := 35) (ty := .Int .U64) (by decide)
  have prior : Same p q d.before := by
    refine ⟨?_,(workerRun path.live).1,(workerRun path.live).2⟩
    simp only [Continuous.counter,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,go⟩ := ok
    split at go <;> try contradiction
    simp only [Option.bind_eq_some_iff,Prod.exists] at go
    obtain ⟨_,_,_,done⟩ := go
    split at done <;> try contradiction
    simp only [Option.bind_eq_some_iff,Prod.exists] at done
    obtain ⟨_,_,_,_,_,done⟩ := done
    split at done <;> try contradiction
    split at done <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
    obtain ⟨_,_,rfl⟩ := done
    rfl
  apply atomic
  intro x live
  refine prior.trans (save (i := 35) ?_ ⟨_,hole,by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩ live)
  intro f a here at35
  rw [actor,slot] at here
  cases here
  cases idx.symm.trans at35
  exact ty

theorem workerRound : Good p q (Continuous.Rounds.action p b q) := by
  unfold Continuous.Rounds.action
  split
  · unfold Continuous.dispatch
    split
    · exact fun _ => (locked ‹_›).trans (same rfl)
    trivial
  · split
    · exact observed ‹_›
    trivial
  · split <;> trivial
  trivial

#print axioms entered
#print axioms workerEnter
#print axioms workerRun
#print axioms locked
#print axioms observed
#print axioms workerRound
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
