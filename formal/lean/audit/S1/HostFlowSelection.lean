import HostStaticFlow

/-! A closed set of entry points. Every direct call checks the target's
    membership. Intrinsics use the host statement rule separately. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema
set_option autoImplicit false

def selection (p : Schema.Program) (slots : List Nat) : Bool :=
  !slots.isEmpty && slots.all fun i => p.fns[i]?.any fun f => accepts p f slots.contains

variable {p : Schema.Program} {slots : List Nat} {i : Nat}

theorem member (ok : selection p slots = true) (inside : i ∈ slots) :
    ∃ f, p.fns[i]? = some f ∧ accepts p f slots.contains = true :=
  (Option.any_eq_true ..).mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i inside)

theorem closedCalls (ok : selection p slots = true) : ClosedCalls p slots.contains := by
  intro j h g index
  obtain ⟨f,slot,valid⟩ := member ok (List.contains_iff_mem.mp h)
  rw [slot] at index
  cases index
  exact valid

#print axioms closedCalls
end Makoto.S1.HostLive.StaticFlow
