import HostFlowSequence

/-! One by-value argument, with the return edge fixed to the actual
    callee slot. Operand and type checks come from the selection. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw
set_option autoImplicit false

def byValue (slot : Nat) : Policy
  | j,[.Value _] => decide (j = slot)
  | _,_ => false

theorem valued {slot j : Nat} {xs : List Arg} (ok : byValue slot j xs = true) :
    j = slot ∧ ∃ o, xs = [.Value o] := by
  unfold byValue at ok
  split at ok
  · exact ⟨of_decide_eq_true ok,_,rfl⟩
  · contradiction

end Makoto.S1.HostLive.StaticFlow.Sequence
