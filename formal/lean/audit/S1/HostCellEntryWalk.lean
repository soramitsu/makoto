import HostCellConstructorPolicy

/-! An ordinary entry can reach its first synchronization operation
    after arbitrary ordinary effects. Preserve the live store, budget,
    tape position, saved frames and allocation cursor at that point.
    Only the constructor decoder can justify leaving the engine. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : HostLive.Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

abbrev engine (obs : Machine.Obs) (o : Heap.Oracle) := HostReserve.engine obs o

def boundary (p : Schema.Program) (b : Raw.Budget)
    (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) : Option (Node obs) := do
  let q : Node obs := ⟨c,s,fun _ => none⟩
  let _ ← make p b q
  return q

def seek (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : Heap.Oracle) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Option (Node obs)
  | 0,_,_ => none
  | n+1,c,s => do
    guard (decide (c.ticks < b.steps))
    match effectAt Raw.machine (engine obs o) p f s c.live.stack with
    | .error .invalid => boundary p b c s
    | .error _ => none
    | .ok d =>
      let e := Raw.step Raw.machine p b d.advice c
      guard ((engine obs o).shape p f d.data && decide (e.status = .running) && d.result.isNone)
      seek p f b o n e.state d.data

structure Hit (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (o : Heap.Oracle) (q : Node obs) : Prop where
  time : q.ctrl.ticks < b.steps
  stopped : effectAt Raw.machine (engine obs o) p f q.data q.ctrl.live.stack = .error .invalid
  made : ∃ d, make p b q = some d
  blank : ∀ i, q.aux i = none

def Arrives (p : Schema.Program) (f : Func) (b : Raw.Budget) (o : Heap.Oracle) (n : Nat)
    (c : Raw.Config Raw.Window) (s : HostBox.Memory obs) (q : Node obs) :=
  Hit p f b o q ∧ ∃ k, k < n ∧ Live Raw.machine (engine obs o) p f b k c s q.ctrl q.data

theorem found (ok : seek p f b o n c s = some q) : Arrives p f b o n c s q := by
  induction n generalizing c s with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq] at ok
    obtain ⟨_,time,ok⟩ := ok
    split at ok <;> try contradiction
    · rename_i stopped
      simp only [boundary,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,made,rfl⟩ := ok
      exact ⟨⟨time,stopped,⟨_,made⟩,fun _ => rfl⟩,0,Nat.zero_lt_succ _,.here _ _⟩
    · rename_i d effect
      simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,decide_eq_true_eq,
        Option.isNone_iff_eq_none] at ok
      obtain ⟨_,⟨⟨shape,status⟩,result⟩,rest⟩ := ok
      obtain ⟨hit,k,lt,path⟩ := ih rest
      exact ⟨hit,k+1,Nat.succ_lt_succ lt,.more ⟨effect,shape,status,result⟩ path⟩

#print axioms found

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
