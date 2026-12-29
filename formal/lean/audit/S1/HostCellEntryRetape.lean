import HostCellEntryArrival

/-! Starting with the replacement tape changes the initial memory.
    All later steps read the tape in the current state. Feed the
    reached pool to the same constructor and service machines. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs root inputsAt)
open Mutex.Accept
open Mutex.Accept.Nested.After.Minimum

variable {chain : Mutex.Chain} {x : Report emptyObs} {replies : Race.Tape}
    {m : Mutex.Machine} {tape : Race.Tape}

def inspected (bs : List UInt8) : Option (Schema.Program × Mutex.Chain × Report emptyObs) := do
  let (p,s) ← qualify bs
  let report ← capture p (trial 1)
  guard (approved 1 report)
  return (p,s,report)

theorem inspectSound (ok : inspected bs = some (p,chain,x)) :
    qualify bs = some (p,chain) ∧ listen bs 1 = some (p,x) := by
  simp only [inspected,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,entry,_,log,_,good,rfl,rfl,rfl⟩ := ok
  refine ⟨entry,?_⟩
  simp only [qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at entry
  obtain ⟨_,_,⟨_,_,checked,_,_,rfl,rfl⟩,_,_,rfl,rfl⟩ := entry
  have dec := (Joined.extract checked).1
  simp only [Decision.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at dec
  obtain ⟨_,readCore,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := dec
  subst_vars
  simp [listen,read,readCore,log,good,guard]

def CompleteRun (p : Schema.Program) (chain : Mutex.Chain) (f : Func)
    (c : Raw.Config Raw.Window) (t : Store) (o : Heap.Oracle) (replies : Race.Tape) :=
  let a := input o replies
  Opening p a chain.first.before f c t ∧ Inventory a f t chain.first.before.data ∧
  ∀ m tape,
    let rel := run p f o m tape
    let start := (6,origin a f c t)
    Joined.Fixed rel 32 start (6,.jobs (.running chain.firstPool)) ∧
    Joined.Finishes rel (destination o) (32 + Race.turns o) start

theorem full (ok : inspected bs = some (p,chain,x)) (same : Related x replies)
    (slot : p.fns[10]? = some f) (start : Raw.beginAt Raw.machine p 10 = some c)
    (frame : Calls.prepare p f [] = some t) (o : Heap.Oracle) :
    CompleteRun p chain f c t o replies := by
  obtain ⟨entry,listenOk⟩ := inspectSound ok
  simp only [qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at entry
  obtain ⟨_,_,⟨prog,_,accepted,_,len,rfl,rfl⟩,_,checked,rfl,rfl⟩ := entry
  obtain ⟨dec,_,verified,_⟩ := Joined.extract accepted
  have base := (exactOpening (o := o) dec checked verified len slot start frame).1
  have first := fun m tape => sameOpening (m := m) (tape := tape) listenOk same base
  have opening := (first (Race.system prog replies o) replies).1
  refine ⟨opening,opening.owners,?_⟩
  intro m tape
  have fixed := (first m tape).2
  refine ⟨fixed,?_⟩
  rw [Nat.add_comm]
  exact fixed.finish (setup dec checked verified)

#print axioms inspectSound
#print axioms full
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
