import HostPayloadTransfer
import HostTypedDurationSharp

/-! Exhaust the scheduler tree for both launch responses. The
    payloads are parameters throughout. There is one observable
    reply for every successful callback, independent of the oracle. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
open Tasks
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {xs ys : List Nat} {s : SharedHeap.State}

open Tasks.Selection.Terminal.Search

def answers : Answers Frame (List Nat) Unit where
  host _ := none
  lock q old := match q with
    | .swap _ ys _ => some [.ok (ys,old)]
    | _ => none

theorem precise : Exact machine answers := by
  constructor
  · intros; contradiction
  intro q i tag call old vs issued found result
  cases q <;> cases issued
  cases found
  rw [List.mem_singleton]
  constructor
  · exact fun eq => ⟨fun _ => false,eq⟩
  rintro ⟨_,eq⟩
  exact eq

def ask (xs ys : List Nat) (n : Nat) (test : List Nat → Bool) :=
  judge machine answers test n (Tasks.initial 0 (.publish xs ys))

theorem six (xs ys : List Nat) : ask xs ys 6 (fun _ => true) = some false := by rfl

theorem seven (xs ys : List Nat) (test : List Nat → Bool) (ok : test (xs ++ ys) = true) :
    ask xs ys 7 test = some true := by
  let one := fun b : Bool => b && true
  let short := one (one (one (test (xs ++ ys))))
  let long := one (one short)
  change some (one (short && one long)) = some true
  unfold long short
  rw [ok]
  rfl

#print axioms precise
#print axioms six
#print axioms seven
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
