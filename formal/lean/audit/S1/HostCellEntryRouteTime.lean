import HostCellEntryStartup

/-! The ordinary driver tests spending before dispatch. A constructor
    search can use that same test. In particular it cannot find another
    constructor by taking a zero-cost control transition at the limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Dispatch

variable {stack : Raw.Spine Raw.Window} {out : Transcript.Run obs} {d : HostBox.Change obs}
    {hit : Option (Node obs)}

theorem blocked (late : b.steps ≤ c.ticks) : seek p f b o n c s = none := by
  cases n with
  | zero => rfl
  | succ => simp [seek,guard,Nat.not_lt_of_ge late]

theorem noRead (late : b.steps ≤ c.ticks) : boundary p b c s = none := by
  let z : Node obs := ⟨c,s,fun _ => none⟩
  change (make p b z).bind (fun _ => some z) = none
  cases eq : make p b z with
  | none => rfl
  | some req =>
    obtain ⟨_,_,site,_⟩ := (Constructor.prepared eq).source
    exact absurd site.room (Nat.not_lt_of_ge late)

def inspectStep (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : Heap.Oracle)
    (n : Nat) (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) :
    X (HostBox.Change obs) → Option (Node obs)
  | .error .invalid => boundary p b c s
  | .error _ => none
  | .ok d =>
    let e := Raw.step Raw.machine p b d.advice c
    if (engine obs o).shape p f d.data && decide (e.status = .running) && d.result.isNone
    then seek p f b o n e.state d.data else none

theorem atStep :
    seek p f b o (n+1) c s =
    if spent Raw.machine b c then none else
      inspectStep p f b o n c s (effectAt Raw.machine (engine obs o) p f s c.live.stack) := by
  by_cases time : c.ticks < b.steps
  · have room : spent Raw.machine b c = false := by unfold spent;split <;> simp [time]
    rw [seek,room]
    cases effectAt Raw.machine (engine obs o) p f s c.live.stack with
    | error why => cases why <;> simp [guard,time,inspectStep]
    | ok d =>
      simp [inspectStep,guard,time]
      split <;> rfl
  · have late := Nat.le_of_not_gt time
    rw [blocked late]
    split
    · rfl
    · cases effectAt Raw.machine (engine obs o) p f s c.live.stack with
      | error why => cases why <;> first | rfl | exact (noRead late).symm
      | ok d =>
        have high := Nat.le_trans late (Sequence.later (p := p) (b := b) d.advice)
        simp only [inspectStep,blocked high,ite_self]

#print axioms blocked
#print axioms noRead
#print axioms atStep

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
