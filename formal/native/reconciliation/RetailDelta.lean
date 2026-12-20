import RetailDecode

/-! Canonical differences in the adapter's 97-slot register bank. Only
slots corresponding to actual instruction destinations are candidates.
Both halves of every vector register are considered separately. -/
namespace NiuePay.RetailDelta
open RetailDecode
set_option autoImplicit false

def owner (k : Nat) := if k < 33 then k else 33 + (k-33)/2

def slots (i : Nat) : List Nat :=
  if i < 33 then [i] else [33+2*(i-33),34+2*(i-33)]

def unpacked (r : Registers) (k : Nat) : Nat :=
  let x := r (owner k)
  if k < 32 then x else if k == 32 then x <<< 28 else field x (64*((k-33)%2)) 64

def changes (r : Registers) (e : Effect) : List Nat :=
  let indices := e.writes.flatMap fun p => slots p.1
  (indices.filter fun k => unpacked r k != unpacked (updated e.writes r) k).mergeSort

theorem covers (k : Nat) : k ∈ slots (owner k) := by
  unfold slots owner
  by_cases h : k < 33
  · simp [h]
  · rw [if_neg h,if_neg (by omega)]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem absent {ws : List (Nat × Nat)} {r : Registers} {k : Nat}
    (off : k ∉ ws.flatMap fun p => slots p.1) :
    unpacked (updated ws r) k = unpacked r k := by
  have h : ws.lookup (owner k) = none := by
    induction ws with
    | nil => rfl
    | cons p tail ih =>
      have miss : owner k ≠ p.1 := by
        intro eq
        apply off
        rw [List.flatMap_cons,← eq]
        exact List.mem_append_left _ (covers k)
      have rest : k ∉ tail.flatMap fun p => slots p.1 :=
        fun found => off (by rw [List.flatMap_cons]; exact List.mem_append_right _ found)
      have no : (owner k == p.1) = false := by simpa using miss
      simp only [List.lookup,no,ih rest]
  simp [unpacked,updated,h]

theorem exactChanges (r : Registers) (e : Effect) (k : Nat) :
    k ∈ changes r e ↔ unpacked r k ≠ unpacked (updated e.writes r) k := by
  simp only [changes,List.mem_mergeSort,List.mem_filter,bne_iff_ne]
  refine ⟨And.right,fun diff => ⟨?_,diff⟩⟩
  exact Classical.byContradiction fun off => diff (absent off).symm

/-- Apply writes from the tail so lookup and replay have the same
priority even before duplicate destinations are rejected. -/
def applyBank (bank : Array Nat) : List (Nat × Nat) → Array Nat
  | [] => bank
  | (i,x)::tail => (applyBank bank tail).setIfInBounds i x

@[simp] theorem extent (bank : Array Nat) (ws : List (Nat × Nat)) :
    (applyBank bank ws).size = bank.size := by
  induction ws with
  | nil => rfl
  | cons p ws ih => simp [applyBank,ih]

theorem register (bank : Array Nat) (ws : List (Nat × Nat)) (i : Nat) (hi : i < bank.size) :
    (applyBank bank ws)[i]? = some (updated ws (fun j => bank[j]?.getD 0) i) := by
  induction ws with
  | nil => simp [updated,applyBank,hi]
  | cons p tail ih =>
    obtain ⟨j,x⟩ := p
    rw [applyBank,Array.getElem?_setIfInBounds,extent,ih]
    by_cases eq : i = j
    · subst j
      simp [updated,List.lookup,hi]
    · have no : (i == j) = false := by simpa using eq
      simp [Ne.symm eq,updated,List.lookup,no]

end NiuePay.RetailDelta

#print axioms NiuePay.RetailDelta.covers
#print axioms NiuePay.RetailDelta.absent
#print axioms NiuePay.RetailDelta.exactChanges
#print axioms NiuePay.RetailDelta.extent
#print axioms NiuePay.RetailDelta.register
