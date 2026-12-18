import AdaptiveSelector

/-!
A reduction tree records all complete 64-bit additions, including the final
horizontal add. A leaf retains CMEQ, NOT, three unsigned widenings
and a low-bit mask. Selecting the slice of a packed register is external.
-/
namespace NiuePay.Selector
set_option autoImplicit false

inductive Reduction where
  | leaf (j : Nat)
  | add (a b : Reduction)

def Reduction.indices : Reduction → List Nat
  | .leaf j => [j]
  | .add a b => a.indices ++ b.indices

def masked (a b : BitVec 8) : BitVec 64 :=
  let equal : BitVec 8 := if a = b then 255 else 0
  let half := (~~~equal).zeroExtend 16
  let word := half.zeroExtend 32
  word.zeroExtend 64 &&& 1

theorem masked_exact (a b : BitVec 8) :
    masked a b = if a = b then 0 else 1 := by
  unfold masked
  split <;> rfl

def Reduction.value (kind : Bytes) : Reduction → BitVec 64
  | .leaf j => masked (kind j) (kind (j+1))
  | .add a b => a.value kind + b.value kind

theorem flatten (t : Reduction) (kind : Bytes) (acc : BitVec 64) :
    t.indices.foldl (lane kind) acc = acc + t.value kind := by
  induction t generalizing acc with
  | leaf j => rw [Reduction.value, masked_exact]; rfl
  | add a b left right =>
    rw [Reduction.indices, List.foldl_append, left, right, BitVec.add_assoc, Reduction.value]

-- A structurally recursive sort allows kernel reduction on the concrete
-- 256 leaves, with no native compiler or external permutation oracle.
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

theorem insert_perm (x : Nat) (xs : List Nat) : (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insert]
    split
    · exact .refl _
    · exact (ih.cons _).trans (.swap _ _ _)

def sort (xs : List Nat) := xs.foldr insert []

theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm x _).trans (ih.cons _)

theorem exactReduction (t : Reduction) (kind : Bytes)
    (sorted : sort t.indices = List.range 256) :
    (t.value kind).toNat = changes kind 256 := by
  have perm : t.indices.Perm (List.range 256) := sorted ▸ (sort_perm t.indices).symm
  simpa [sample, flatten] using exactSample kind t.indices perm

theorem matchesReduction (t : Reduction) (kind : Bytes) (n : BitVec 64)
    (sorted : sort t.indices = List.range 256) :
    execute released n kind =
      some (decide (1024 ≤ n.toNat ∧ 96 ≤ (t.value kind).toNat)) := by
  rw [exactResult, exactReduction t kind sorted]

#print axioms masked_exact
#print axioms flatten
#print axioms exactReduction
#print axioms matchesReduction
end NiuePay.Selector
