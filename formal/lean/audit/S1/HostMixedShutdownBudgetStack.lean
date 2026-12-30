import HostMixedShutdownBudget

/-! A loop counter is private to a particular dynamic invocation.
    Nested loops and calls start with fresh counters. The paid stack
    includes the unexecuted code of every suspended caller. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def phaseCost (k h b : Nat) : Phase → Nat
  | .head => b + k * (1+h+b)
  | _ => cost k h b

inductive Stack (p : Program) (i d : Nat) : Spine Block → List Nat → Nat → Prop where
  | empty : Stack p i d [] [] 0
  | block {xs ns code n m} (part : Code p i code n d) (rest : Stack p i d xs ns m) :
      Stack p i d (.block code::xs) ns (n+m)
  | loop {xs ns n k h b phase first} {l : Loop}
      (head : Code p i l.head h d) (body : Code p i l.body b d)
      (rest : Stack p i d xs ns n) :
      Stack p i d (.loop l phase first::xs) (k::ns) (phaseCost k h b phase + n)

inductive Saved (p : Program) : Nat → List (Frame Block) → List (List Nat) → Nat → Prop where
  | empty {d} : Saved p d [] [] 0
  | push {d frames ns more n m} {f : Frame Block}
      (first : Stack p f.fid (d+1) f.stack ns n) (rest : Saved p (d+1) frames more m) :
      Saved p d (f::frames) (ns::more) (n+m)

structure Tokens where
  here : List Nat := []
  callers : List (List Nat) := []

def Paid (p : Program) (b : Budget) (t : Tokens) (c : Config Block) : Prop :=
  ∃ d n m, Stack p c.live.fid d c.live.stack t.here n ∧ Saved p d c.saved t.callers m ∧
    c.ticks + n + m ≤ b.steps ∧ c.saved.length + d < b.depth

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

theorem Stack.pop (h : Stack p fid d xs ns n) :
    match unwind true 0 xs with
    | .ok out => ∃ m, Stack p fid d out ns.tail m ∧ m ≤ n
    | .error why => why ≠ Trap.steps ∧ why ≠ Trap.depth := by
  induction h with
  | empty => exact ⟨by decide,by decide⟩
  | @block xs ns code n m part rest ih =>
    rw [unwind]
    split at ih
    · obtain ⟨_,kept,le⟩ := ih
      exact ⟨_,kept,by omega⟩
    exact ih
  | @loop xs ns n k h b phase first l head body rest ih =>
    cases phase with
    | head => exact ⟨by decide,by decide⟩
    | top | body => exact ⟨_,rest,Nat.le_add_left _ _⟩

theorem phaseTop : phaseCost k n m .top = 1 + n + phaseCost k n m .head := by
  simp only [phaseCost,top]
  omega

theorem phaseHead : phaseCost (k+1) n m .head = m + phaseCost k n m .body := rfl

#print axioms Stack.pop
#print axioms phaseTop
#print axioms phaseHead
end Makoto.S1.Raw.EchoBudget
