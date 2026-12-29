import FrameCursor

/-! A time bound on outer driver iterations. Each charged transition
    may add four units of pending work. All other transitions strictly
    reduce that work, including branchless visits to empty loop heads. -/

namespace NativeProof.Frames.Cursor
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000


def cost : Cont → Nat
  | .block _ => 1
  | .top _ _ _ => 0
  | .head _ _ _ => 3
  | .body _ _ _ => 1

def pending : List Cont → Nat
  | [] => 0
  | c :: k => cost c + pending k

def waiting : List Caller → Nat
  | [] => 0
  | fr :: stack => pending fr.conts + waiting stack

def clock : State → Nat
  | .live n stack _ k => 5 * (maxSteps - n) + waiting stack + pending k
  | .done n stack _ _ => 5 * (maxSteps - n) + waiting stack + 1

variable {p : Program} {x y : State}

theorem decreases (go : Step p maxSteps maxDepth x y) : clock y < clock x := by
  cases go <;> simp only [clock,waiting,pending,cost] <;>
    first | omega | (have delta := (paid (by assumption)).2; omega)

/-- A single iteration of the cursor driver always makes progress.
    The general projection also allowed stuttering by the Rust source. -/
inductive Strict (p : Program) : State → State → Prop where
  | one {x y : State} (go : Step p maxSteps maxDepth x y) : Strict p x y
  | pop {x y : State} {n : Nat} {top : Caller} {rest : List Caller} {s : Slots} {v : Value}
      (returned : Step p maxSteps maxDepth x (.done n (top::rest) s v))
      (restore : Step p maxSteps maxDepth (.done n (top::rest) s v) y) : Strict p x y

theorem progress (go : Strict p x y) : Progress p x y := by
  cases go with
  | one step => exact .one step
  | pop ret restore => exact .pop ret restore

theorem charged (go : Strict p x y) : clock y < clock x := by
  cases go with
  | one step => exact decreases step
  | pop ret restore => exact Nat.lt_trans (decreases restore) (decreases ret)

end NativeProof.Frames.Cursor
