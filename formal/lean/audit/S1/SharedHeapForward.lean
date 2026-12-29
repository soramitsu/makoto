import SharedHeapReachable

/-! A family of scheduler programs with arbitrary nesting depth.
    The current task can give its entire list of references to a worker.
    Refusal returns the list locally. On success the caller retains only
    a join right, and receives the list by consuming the completed slot. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Forward
open Tasks
set_option autoImplicit false
set_option maxHeartbeats 3000000

inductive Frame where
  | give (depth : Nat) (refs : List Nat)
  | wait (child : Nat)
  | finish (refs : List Nat)

def resume (xs : List Nat) : Option Nat → Frame
  | none => .finish xs
  | some child => .wait child

def machine : Machine Frame (List Nat) Unit where
  dispatch
    | .give 0 xs | .finish xs => .ret xs
    | .give (n+1) xs => .spawn 1 (.give n xs) (resume xs)
    | .wait i => .join i 1 .finish
  wrap _ x _ := x

def owners : View Frame (List Nat) where
  stack
    | .give _ xs | .finish xs => xs
    | .wait _ => []
  result := id

def rights : Rights.RightsOf Frame
  | .wait i,t => t = .worker i 1
  | _,_ => False

def spec (xs : List Nat) : Spec Frame (List Nat) where
  frame _ q := match q with
    | .give _ ys | .finish ys => ys = xs
    | .wait _ => True
  result _ ys := ys = xs
  cell _ _ := False

def pay : Frame → Nat
  | .give n _ => 3*n+1
  | .wait _ => 2
  | .finish _ => 1

variable {xs : List Nat} {n : Nat} {s : SharedHeap.State}

theorem goals : Tasks.AllGoals machine (spec xs) := by
  intro tag q h
  match q with
  | .give 0 _ | .finish _ => exact h
  | .give (_+1) _ => exact ⟨h,h,fun _ => trivial⟩
  | .wait _ => exact fun _ eq => eq

theorem handles : Rights.Policy rights machine (spec xs) := by
  intro tag q _
  match q with
  | .give 0 _ | .finish _ => trivial
  | .give (_+1) _ =>
    refine ⟨fun _ h => h,fun _ h => h,fun _ _ => ?_⟩
    exact ⟨fun _ h => .inr h,fun _ _ _ h => False.elim h⟩
  | .wait _ => exact ⟨rfl,fun _ _ h => False.elim h⟩

theorem transfers : discipline owners machine (spec xs) 0 := by
  intro a u i tag q _ aligned _
  have good := aligned.good
  match q with
  | .give 0 ys | .finish ys => exact fun _ => ⟨u,Balance.refl good ys⟩
  | .give (_+1) ys => exact ⟨⟨u,Balance.refl good ys⟩,⟨u,Balance.refl good ys⟩⟩
  | .wait _ => exact fun ys _ => ⟨u,Balance.refl good ys⟩

theorem ranked : Bound.ranked machine (spec xs) pay := by
  intro tag q _
  match q with
  | .give 0 _ | .finish _ => exact ⟨by simp [pay],trivial⟩
  | .give (k+1) _ =>
    change 0 < 3*(k+1)+1 ∧ 1 < 3*(k+1)+1 ∧ ∀ _ : Nat, 2 + (3*k+1) < 3*(k+1)+1
    exact ⟨by omega,by omega,fun _ => by omega⟩
  | .wait _ => exact ⟨by simp [pay],fun _ => by simp [pay]⟩

theorem accepted (good : Good s) (same : s.refs = xs) :
    Checked owners machine (spec xs) rights 0 (.give n xs) s := by
  refine ⟨goals,rfl,transfers,⟨good,?_⟩,handles,?_,fun _ h => h⟩
  · intro i
    rw [same,startPool]
    dsimp only
    rw [Schedule.push]
    change xs.count i = 0 + xs.count i
    exact (Nat.zero_add _).symm
  · intro tag q _
    match q with
    | .give 0 _ | .give (_+1) _ | .finish _ | .wait _ => trivial

theorem allOrders (good : Good s) (n : Nat) :
    Bound.finishes machine (fun ys => ys = s.refs) (3*n+1)
      (Tasks.initial 0 (.give n s.refs)) :=
  (accepted (n := n) good rfl).bounded ranked

theorem prefixAligned (good : Good s) (n : Nat) {b : Pool Frame (List Nat)}
    (steps : Reachable machine (Tasks.initial 0 (.give n s.refs)) (.running b)) :
    liveContract owners s b ∧ ∃ out, Step machine (.running b) out := by
  have ok := (accepted (n := n) good rfl).correct steps
  exact ⟨ok.2.2,ok.2.1.2.2⟩

end Makoto.S1.Raw.Full.SharedHeap.Schedule.Forward
