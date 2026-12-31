import HostTypedFollowPath

/-! A committing atomic update fills slot 35. Derive its lack of
    ordinary owners from the checked destination and the typed resumed
    worker, for the value actually read out of the scheduler table. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

variable {d : Continuous.Counter} {old : Raw.Full.Value}

theorem ownerless (fit : Raw.Full.fits p true 64 (.Int .U64) old = true) :
    old.owners = [] := by
  cases old with
  | node kind fields =>
    cases kind <;> cases fields <;> simp [Raw.Full.fits,Raw.Full.Value.owners,Raw.Full.Kind.owns] at fit ⊢

theorem writeSeen (views : List Nat) (pos : Nat) (xs : List Raw.Full.Value) (i : Nat)
    (hole : xs[i]? = some Raw.Full.empty) (free : old.owners = []) :
    Calls.seen views pos (xs.set i old) = Calls.seen views pos xs := by
  induction xs generalizing i pos with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hole
      subst x
      simp [Calls.seen,free,Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]
    | succ i =>
      have tail := ih (pos+1) i (by simpa using hole)
      simp only [Calls.seen,List.zipIdx_cons,List.flatMap_cons,List.set_cons_succ] at tail ⊢
      rw [tail]

theorem writeBooks (a : Calls.State) (hole : a.live.store.locals[i]? = some Raw.Full.empty)
    (free : old.owners = []) :
    Calls.engine.books (Machine.put a (EchoCounter.put a.live.store i old)) =
      Calls.engine.books a := by
  simp only [Engine.books,Calls.engine,Machine.put,EchoCounter.put,Calls.State.acts,
    List.flatMap_cons,Calls.Act.ids,writeSeen _ _ _ i hole free]

theorem observedOld (hit : Continuous.counter p worker n q = some d)
    (shape : Calls.shape p (d.k 35 old).data.host.calls = true) :
    old.owners = [] := by
  obtain ⟨close,_,g,_,_,_,_,slot,path,_,_,_,hole,_⟩ := Continuous.located hit
  have actor : d.before.data.host.calls.live.fid = 7 :=
    path.finish.current.symm.trans (Duration.beforeCounter hit).1
  have localOK : EchoClose.layout p g = true := by
    simp only [EchoClose.accepts,slot,Option.any_some,Bool.and_eq_true] at close
    exact close.2.1.1.1.2
  obtain ⟨decl,idx,_,ty⟩ := EchoClose.field localOK (i := 35) (ty := .Int .U64) (by decide)
  simp only [Continuous.Counter.k,WorkerTurn.save,WorkerTurn.install,Machine.put,Calls.shape,
    Calls.State.acts,List.all_cons,Bool.and_eq_true,actor,slot] at shape
  have here := shape.1
  simp only [typed,Bool.and_eq_true,Static.zipAll] at here
  have lt := (List.getElem?_eq_some_iff.mp hole).choose
  have value : (EchoCounter.put (store d.before) 35 old).locals[35]? = some old := by
    simp [EchoCounter.put,lt]
  have fit := here.2 _ _ _ value idx
  rw [ty] at fit
  exact ownerless fit

theorem updated (clear : Clear q) (ready : Observed p worker q)
    (hit : Continuous.counter p worker n q = some d)
    (shape : Calls.shape p (d.k 35 old).data.host.calls = true) :
    Clear (d.k 35 old) := by
  obtain ⟨_,_,_,_,_,_,_,_,path,_,_,_,hole,_⟩ := Continuous.located hit
  have free := (prefixes ready clear _ _ _ _ path.live).2.1
  exact (writeBooks _ hole (observedOld hit shape)).trans free

#print axioms ownerless
#print axioms writeSeen
#print axioms writeBooks
#print axioms observedOld
#print axioms updated
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
