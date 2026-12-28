import DataStaticType

/-! A shared byte slice borrowed from a literal array in the Core constant
    table. The declaration, initializer and elements must agree on U8.
    Values are copied into the call model without any storage identity. -/
namespace Makoto.S1.Raw.Full.Constant
open Schema
set_option autoImplicit false

private def literal : Spec → Option Nat
  | ⟨.Int s,.Int .U8,_⟩ => do
    let n ← s.toNat?
    guard (s = toString n)
    return n
  | _ => none

private def array : ConstDef → Option (List Nat)
  | ⟨_,.Array (.Int .U8) n,⟨.Array es,.Array (.Int .U8) m,_⟩,_,_⟩ => do
    guard (n = m ∧ m = es.length)
    es.mapM literal
  | _ => none

def bytes (p : Program) (i : Nat) : Option (List Nat) := do
  let c ← p.consts[i]?
  let xs ← array c
  guard (xs.length < 2^64 ∧ (xs.all fun b => b < 256) = true)
  return xs

def value (xs : List Nat) : Value :=
  .node .array (xs.map fun b : Nat => number b .U8)

variable {p : Program} {i : Nat} {xs : List Nat}

theorem limits (h : bytes p i = some xs) : xs.length < 2^64 ∧ ∀ b ∈ xs, b < 256 := by
  simp only [bytes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,ok,rfl⟩ := h
  simpa [guard,List.all_eq_true] using ok

theorem typed (h : bytes p i = some xs) : Static.Has p false (.Slice (.Int .U8)) (value xs) := by
  obtain ⟨len,all⟩ := limits h
  refine .slice (by simpa using len) ?_
  intro v inside
  obtain ⟨b,member,rfl⟩ := List.mem_map.mp inside
  apply Static.Has.number
  have := all b member
  simp [Data.inRange,Data.bits,Data.signed]
  omega

theorem live (xs : List Nat) : (value xs).live = true := by
  simp [value,Value.live,Value.every,number,filled]

theorem owners (xs : List Nat) : (value xs).owners = [] := by
  simp [value,Value.owners,Kind.owns,number]

#print axioms typed
#print axioms live
#print axioms owners
end Makoto.S1.Raw.Full.Constant
