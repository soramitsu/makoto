import HostPayloadTrace

/-! Exchange two arbitrary lists of references. If launching the
    worker fails the parent does the exchange. Otherwise the parent
    joins the worker before extracting the replacement payload. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
open Tasks
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {xs ys : List Nat} {s : SharedHeap.State}

inductive Frame where
  | publish (xs ys : List Nat)
  | launch (i : Nat) (ys : List Nat)
  | swap (i : Nat) (ys : List Nat) (worker : Bool)
  | wait (i j : Nat)
  | take (i : Nat) (xs : List Nat)
  | done (xs : List Nat)

def resume (i : Nat) (ys : List Nat) : Option Nat → Frame
  | none => .swap i ys false
  | some j => .wait i j

def exchange (i : Nat) (ys : List Nat) (worker : Bool) : Lock Frame (List Nat) Unit where
  body old _ answer := answer = .ok (ys,old)
  requires _ := True
  ensures old next result := next = ys ∧ result = old
  resume := if worker then Frame.done else Frame.take i

def machine : Machine Frame (List Nat) Unit where
  dispatch
    | .publish first second => .newCell ⟨.mutex,2,first⟩ (fun i => .launch i second)
    | .launch i second => .spawn 1 (.swap i second true) (resume i second)
    | .swap i second worker => .withLock i 2 (exchange i second worker)
    | .wait i j => .join j 1 (.take i)
    | .take i first => .intoInner i .mutex 2 (fun second => .done (first ++ second))
    | .done result => .ret result
  wrap _ x _ := x

def spec : Spec Frame (List Nat) where
  frame _ _ := True
  result _ _ := True
  cell _ _ := True

def owners : View Frame (List Nat) where
  stack
    | .publish first second => first ++ second
    | .launch _ second | .swap _ second _ => second
    | .wait _ _ => []
    | .take _ first | .done first => first
  result := id

def read (c : Tasks.Cell (List Nat)) := c.value

theorem goals : Tasks.AllGoals machine spec := by
  intro tag q _
  cases q with
  | publish => exact ⟨trivial,fun _ => trivial⟩
  | launch => exact ⟨trivial,trivial,fun _ => trivial⟩
  | swap i ys worker =>
    refine ⟨fun _ _ => trivial,fun old _ _ _ => ⟨ys,old,rfl⟩,?_,by intros; trivial⟩
    intro old _ _ _ out body
    exact ⟨ys,old,body,trivial,rfl,rfl⟩
  | wait | take => exact fun _ _ => trivial
  | done => trivial

theorem swapped (ok : Good s) (xs ys : List Nat) :
    Balance s s (xs ++ ys) (ys ++ xs) :=
  ⟨⟨ok,.refl _⟩,fun id => by simp only [List.count_append]; omega⟩

theorem policy : Policy (· = s) owners read machine 0 (.publish xs ys) := by
  intro a _ u same hold i tag q _
  have good := hold.good
  cases q with
  | publish first second => exact ⟨u,same,swapped good first second⟩
  | launch _ second =>
    exact ⟨⟨u,same,Balance.refl good second⟩,⟨u,same,Balance.refl good second⟩⟩
  | swap j second worker =>
    intro old o after result found ran
    change (Except.ok (after,result) : Except Unit _) = .ok (second,old) at ran
    cases ran
    cases worker <;> exact ⟨u,same,swapped good second old⟩
  | wait => exact fun first _ => ⟨u,same,Balance.refl good first⟩
  | take _ first => exact fun second _ => ⟨u,same,Balance.refl good (first ++ second)⟩
  | done first => exact ⟨u,same,Balance.refl good first⟩

#print axioms goals
#print axioms swapped
#print axioms policy
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
