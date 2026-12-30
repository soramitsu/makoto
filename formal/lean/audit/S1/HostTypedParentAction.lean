import HostTypedParentWrite

/-! Local obligations at an emitted scheduling action. The listener
    can retain its own frame across either outcome of a spawn. -/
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


def Cell (c : Tasks.Cell Raw.Full.Value) :=
  c.kind = .atomic → AtomicWords.typed .U64 c.value

def Good (p : Schema.Program) (q : Start) : Mutex.Act → Prop
  | .next u => Same p q u
  | .host reply k => ∀ x, reply x → Same p q (k x)
  | .spawn _ _ k => ∀ id, Same p q (k id)
  | .newCell c k => Cell c ∧ ∀ id, Same p q (k id)
  | .withLock _ _ call => ∀ v, Same p q (call.resume v)
  | .atomic _ t op => t = 3 ∧ ∀ x, AtomicWords.typed .U64 x →
      Same p q (op.commit AtomicWords.add x).1 ∧
      AtomicWords.typed .U64 (op.commit AtomicWords.add x).2
  | .join .. | .intoInner .. => False
  | .fault .. | .ret .. => True

theorem atomic {site : EchoCounter.Site} {k : EchoCounter.K Start}
    (ok : ∀ x, AtomicWords.typed .U64 x → Same p q (k (EchoCounter.dst site) x)) :
    Good p q (.atomic j 3 (EchoCounter.op site k)) := by
  refine ⟨rfl,fun x live => ?_⟩
  unfold EchoCounter.op
  split
  · exact ⟨ok x live,AtomicWords.closed live ⟨1,rfl,by decide⟩⟩
  exact ⟨ok x live,live⟩

theorem cellTyped {x : Raw.Full.Value} (h : Static.Has p false (.Int .U64) x) :
    AtomicWords.typed .U64 x := by
  cases h with
  | gap h => contradiction
  | number h => exact ⟨_,rfl,h⟩

theorem registeredCell {d : Constructor.Request} (ready : Constructor.Ready p b q d) :
    Good p q (.newCell d.cell (Constructor.registered p b q d)) := by
  obtain ⟨_,_,_,src⟩ := ready.source
  constructor
  · intro kind
    have typed := src.valid.2
    rw [kind] at typed
    exact cellTyped typed.2
  intro id
  refine ⟨rfl,?_,fun _ => ready.shape⟩
  change (Calls.engine.books (Machine.put q.data.host.calls d.rest)).Perm _
  have load := ready.read
  obtain ⟨_,_,_,layout⟩ := src.layout
  cases kind : d.cell.kind <;> rw [kind] at layout
  · obtain ⟨_,_,k,arg,_⟩ := layout
    rw [arg] at load
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Store.replace,Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at load
    obtain ⟨_,_,_,⟨_,_,rfl⟩,_,rest⟩ := load
    rw [← rest]
    exact List.Perm.of_eq (written (s := q.data.host.calls)
      (i := k) ⟨_,(ready.consumed k arg).1,src.valid.1⟩ (v := Raw.Full.empty) (by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]))
  · obtain ⟨_,_,_,_,arg⟩ := layout
    rw [arg] at load
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at load
    obtain ⟨_,_,_,rest⟩ := load
    rw [← rest]
    exact List.Perm.refl _

theorem machine (old : Good p q (m.dispatch q)) :
    Good p q ((Constructor.machine p b o m).dispatch q) := by
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback]
  split
  · exact registeredCell (Constructor.prepared ‹_›)
  split
  · exact retained rfl rfl
  exact old

#print axioms atomic
#print axioms cellTyped
#print axioms registeredCell
#print axioms machine
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
