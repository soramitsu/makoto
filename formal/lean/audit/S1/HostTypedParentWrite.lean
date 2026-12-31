import HostTypedParentPath

/-! Check both parent destinations against every possible activation.
    This permits a local argument at a reached atomic instruction,
    including recovery from a failed spawn. -/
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

def check (p : Schema.Program) : Bool :=
  p.fns.all fun g => [42,46].all fun i => g.locals[i]?.all fun d => decide (d.ty = .Int .U64)

def WordSlot (p : Schema.Program) (q : Start) (i : Nat) :=
  ∀ g d, p.fns[q.data.host.calls.live.fid]? = some g →
    g.locals[i]? = some d → d.ty = .Int .U64

theorem slot (ok : check p = true) (which : i ∈ [42,46]) : WordSlot p q i := by
  intro g d read atSlot
  have found := List.all_eq_true.mp (List.all_eq_true.mp ok g (List.mem_of_getElem? read)) i which
  simpa [atSlot] using found

theorem writeSeen {v : Raw.Full.Value} (views : List Nat) (pos : Nat)
    (values : List Raw.Full.Value) (i : Nat)
    (blank : ∃ w, values[i]? = some w ∧ w.owners = []) (free : v.owners = []) :
    Calls.seen views pos (values.set i v) = Calls.seen views pos values := by
  induction values generalizing i pos with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at blank
      simp [Calls.seen,free,blank]
    | succ i =>
      have tail := ih (pos+1) i (by simpa using blank)
      simp only [Calls.seen,List.zipIdx_cons,List.flatMap_cons,List.set_cons_succ] at tail ⊢
      rw [tail]

theorem written {v : Raw.Full.Value} {s : Calls.State}
    (blank : EchoCounter.writable s.live.store i) (free : v.owners = []) :
    Calls.engine.books (Machine.put s (EchoCounter.put s.live.store i v)) =
      Calls.engine.books s := by
  simp only [Engine.books,Calls.engine,Machine.put,EchoCounter.put,Calls.State.acts,
    List.flatMap_cons,Calls.Act.ids,writeSeen _ _ _ i blank free]

theorem typedWord {s : Store} {x : Raw.Full.Value} (ready : typed p f s = true)
    (kind : ∀ d, f.locals[i]? = some d → d.ty = .Int .U64)
    (value : AtomicWords.typed .U64 x) : typed p f (EchoCounter.put s i x) = true := by
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at ready ⊢
  refine ⟨by simpa [EchoCounter.put] using ready.1,?_⟩
  intro j v d stored found
  by_cases eq : i = j
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    rw [← ready.1] at lt
    simp [EchoCounter.put,lt] at stored
    subst v
    rw [kind d found]
    obtain ⟨a,rfl,range⟩ := value
    simpa [Raw.Full.fits,number] using range
  exact ready.2 _ _ _ (by simpa [EchoCounter.put,eq] using stored) found

theorem save {x : Raw.Full.Value} (atSlot : WordSlot p q i)
    (blank : EchoCounter.writable (store q) i) (value : AtomicWords.typed .U64 x) :
    Same p q (WorkerTurn.save q c q.data.host i x) := by
  have free : x.owners = [] := by
    obtain ⟨a,rfl,_⟩ := value
    exact EchoCounter.wordFree a
  refine ⟨rfl,?_,?_⟩
  · exact List.Perm.of_eq (written (s := q.data.host.calls) blank free)
  intro shape
  simp only [Shape,WorkerTurn.save,WorkerTurn.install,Machine.put,Calls.shape,
    Calls.State.acts,List.all_cons,Bool.and_eq_true] at shape ⊢
  cases hit : p.fns[q.data.host.calls.live.fid]? with
  | none => rw [hit] at shape; exact shape
  | some g =>
    rw [hit] at shape
    exact ⟨typedWord shape.1 (fun d => atSlot g d hit) value,shape.2⟩

#print axioms slot
#print axioms writeSeen
#print axioms written
#print axioms typedWord
#print axioms save
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
