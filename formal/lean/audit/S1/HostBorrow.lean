import HostFlowSequence

/-! The direct edge of the caller is restricted to a single shared range.
    The leaf is selected alongside the caller in the static flow check. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false

def borrow (slot : Nat) : Policy
  | j,[.Shared ⟨_,[.Range _ _]⟩] => decide (j = slot)
  | _,_ => false

theorem borrowed {slot j : Nat} {xs : List Arg} (ok : borrow slot j xs = true) :
    j = slot ∧ ∃ l a b, xs = [.Shared ⟨l,[.Range a b]⟩] := by
  unfold borrow at ok
  split at ok
  · exact ⟨of_decide_eq_true ok,_,_,_,rfl⟩
  · contradiction

def caller (p : Schema.Program) (i slot : Nat) : Bool :=
  selection p [i,slot] &&
    (p.fns[i]?.bind (·.body)).any (chain p (borrow slot))

end Makoto.S1.HostLive.StaticFlow.Sequence
