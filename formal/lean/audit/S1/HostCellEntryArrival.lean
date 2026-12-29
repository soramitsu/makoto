import HostCellEntryResume

/-! Use the actual Echo entry with a different tape. The log tests
    only the three requests made before synchronization. The remaining
    tape stays in the live parent and is part of the node equality. -/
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

def input (o : Heap.Oracle) (replies : Race.Tape) :=
  transfer (trial 1) o replies

def Related (x : Report emptyObs) (replies : Race.Tape) : Prop :=
  agrees replies x.log ∧ unused replies x.log = unused (inputsAt 1) x.log

theorem recordedEntry (ok : listen bs 1 = some (p,x)) :
    capture p (trial 1) = some x ∧ x.length = 32 ∧ x.result = none ∧ Related x (inputsAt 1) := by
  have h := reviewed ok
  have reading := h.decoded
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at reading
  obtain ⟨_,_,_,taken,rfl,rfl⟩ := reading
  exact ⟨taken,h.steps,h.status,originalTape taken,rfl⟩

theorem sameOpening (ok : listen bs 1 = some (p,x)) (same : Related x replies)
    (op : Opening p (original o) chain.first.before f c t) :
    Opening p (input o replies) chain.first.before f c t ∧
      Joined.Fixed (run p f o m tape) 32 (6,origin (input o replies) f c t)
        (6,.jobs (.running chain.firstPool)) := by
  obtain ⟨recording,len,hit,_⟩ := recordedEntry ok
  have passed := replayNode recording hit same.1 same.2 o
  have switched : enter p (input o replies) = some chain.first.before :=
    passed.trans (open_iff.mpr ⟨_,_,_,op⟩)
  obtain ⟨g,z,u,new⟩ := open_iff.mp switched
  cases Option.some.inj (op.function.symm.trans new.function)
  cases Option.some.inj (op.initial.symm.trans new.initial)
  cases Option.some.inj (op.prepared.symm.trans new.prepared)
  have live := beforeNode recording hit same.1 new
  rw [len] at live
  refine ⟨new,?_⟩
  exact untilSwitch (a := original o) (k := 31) (n := 64) new.arrived.1 (by decide) live

#print axioms recordedEntry
#print axioms sameOpening
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
