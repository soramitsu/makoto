import HostCellEntryBranches

/-! Matching only the issued replies is enough to reach the same
    point with the actual unread input. No constraint is placed on
    this suffix or on the allocator, including in saved frames. -/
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

open Mutex.Accept.Choices (Forced Solo)
variable {w v : Mutex.Start} {d : Request} {wrap : Wrap} {pool : Mutex.Table}
    {kind : Tasks.Kind} {value : Option Raw.Full.Value}

theorem differentTape (ok : capture p (trial 1) = some x) (hit : x.result = none)
    (same : agrees replies x.log) (base : enter p (original o) = some w) :
    enter p (input o replies) = some (later w (unused replies x.log)) := by
  obtain ⟨_,_,room,f,c,t,_,all⟩ := captured ok
  have left := all replies same o 0 64
  have right := all _ (originalTape ok) o 0 64
  change x.length ≤ 64 at room
  simp only [Verdict,Nat.not_lt_of_le room,ite_false,Matches,hit] at left right
  cases Option.some.inj (base.symm.trans right.1)
  exact left.1

theorem arbitrarySuffix (ok : listen bs 1 = some (p,x)) (same : agrees replies x.log)
    (op : Opening p (original o) chain.first.before f c t) :
    let rs := unused replies x.log
    let q := later chain.first.before rs
    Opening p (input o replies) q f c t ∧
      Joined.Fixed (run p f o m tape) 32 (6,origin (input o replies) f c t)
        (6,.jobs (.running (init chain rs))) := by
  obtain ⟨recording,len,hit,_⟩ := recordedEntry ok
  have switched := differentTape recording hit same (open_iff.mpr ⟨_,_,_,op⟩)
  obtain ⟨g,z,u,new⟩ := open_iff.mp switched
  cases Option.some.inj (op.function.symm.trans new.function)
  cases Option.some.inj (op.initial.symm.trans new.initial)
  cases Option.some.inj (op.prepared.symm.trans new.prepared)
  have live := beforeNode recording hit same new
  rw [len] at live
  refine ⟨new,?_⟩
  exact untilSwitch (a := original o) (k := 31) (n := 64) new.arrived.1 (by decide) live

#print axioms differentTape
#print axioms arbitrarySuffix
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
