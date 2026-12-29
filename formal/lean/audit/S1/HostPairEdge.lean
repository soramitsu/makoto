import HostFlowSequence

/-! Two by-value arguments, with the return edge fixed to the actual
    callee slot. Operand and type checks come from the selection. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw
set_option autoImplicit false

def pairValues (slot : Nat) : Policy
  | j,[.Value _,.Value _] => decide (j = slot)
  | _,_ => false

theorem paired {slot j : Nat} {xs : List Arg} (ok : pairValues slot j xs = true) :
    j = slot ∧ ∃ a b, xs = [.Value a,.Value b] := by
  unfold pairValues at ok
  split at ok
  · exact ⟨of_decide_eq_true ok,_,_,rfl⟩
  · contradiction

end Makoto.S1.HostLive.StaticFlow.Sequence
