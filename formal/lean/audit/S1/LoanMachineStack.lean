import CoreVCMixedMachine

/-! The pending call signature is read from the existing control stack.
This balance result uses only one raw scalar transition, including the
transitions for loop tests and both alternatives of a conditional. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Key := Nat × List Int

def pendingCalls : List Machine.Task → List Key
  | [] => []
  | .restore _ c _ xs _ :: rest => (c.target,xs) :: pendingCalls rest
  | _ :: rest => pendingCalls rest

def balanced (before after : List Key) : Machine.Label → Prop
  | .silent => before = after
  | .push j xs => (j,xs) :: before = after
  | .pop e => before = (e.target,e.args) :: after

theorem balance {p : Schema.Program} {c c' : Machine.Config} {l : Machine.Label}
    (edge : Machine.step p c = some (l,c')) :
    balanced (pendingCalls c.stack) (pendingCalls c'.stack) l := by
  unfold Machine.step at edge
  split at edge <;> try contradiction
  all_goals
    try simp only [bind,Option.bind,pure] at edge
    repeat' first | contradiction | (cases edge; rfl) | dsimp only at edge | split at edge

#print axioms balance
end Makoto.S1.Loans.Nested.Borrow.Joint
