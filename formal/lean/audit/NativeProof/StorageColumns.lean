import audit.NativeProof.StorageColumnsSource
import audit.NativeProof.TranslateRoots

namespace NativeProof.StorageColumns

abbrev Entries := List (Nat × Nat)

def allocate (slots : Entries) (binder : Nat) :=
  if slots.any (fun e => e.1 == binder) then slots
  else slots ++ [(binder, slots.length + (if nextSlot then 1 else 2))]

def dense (slots : Entries) := slots.map Prod.snd = List.range' 1 slots.length

theorem dense_empty : dense [] := rfl

theorem dense_allocate (slots : Entries) (binder : Nat) (h : dense slots) :
    dense (allocate slots binder) := by
  unfold allocate
  split
  · exact h
  · simp only [dense, List.map_append, List.map_cons, List.map_nil, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, nextSlot, ↓reduceIte] at *
    rw [h, ← List.range'_append_1 (s := 1) (m := slots.length) (n := 1)]
    simp [Nat.add_comm]

def columns (slots : Entries) : List Nat :=
  (slots.mergeSort (fun x y => x.1 ≤ y.1)).map (fun e => if storedOrder then e.2 else e.1)

theorem emitted_order (slots : Entries) (h : dense slots) :
    (columns slots).Perm (List.range' 1 slots.length) := by
  rw [← h]
  simpa only [columns, storedOrder, ↓reduceIte] using
    (List.mergeSort_perm slots (fun x y => decide (x.1 ≤ y.1))).map Prod.snd

def kept (used j : Nat) := decide (j ≤ used)

theorem all_used (used width : Nat) (fits : used ≤ width) :
    (List.range' 1 width).filter (kept used) = List.range' 1 used := by
  rw [← Nat.add_sub_of_le fits, ← List.range'_append_1, List.filter_append]
  have yes : (List.range' 1 used).filter (kept used) = List.range' 1 used := by
    apply List.filter_eq_self.mpr
    intro a ha
    have ha := List.mem_range'_1.mp ha
    simp [kept]; omega
  have no : (List.range' (1 + used) (width - used)).filter (kept used) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have ha := List.mem_range'_1.mp ha
    simp [kept]; omega
  simp [yes, no]

theorem projection_order (slots : Entries) (width : Nat) (h : dense slots) (fits : slots.length ≤ width) :
    (columns slots).Perm ((List.range' 1 width).filter (kept slots.length)) := by
  rw [all_used _ _ fits]
  exact emitted_order slots h

def constant (n : Int) : Row := fun j => if j = 0 then n else if clearTail then 0 else 1
def basis (slot : Nat) : Row := fun j => if j = (if writeBasis then slot else 0) then 1 else constant 0 j
def mostNegative (x : Int) : Int := if (if strictSign then x < 0 else x ≤ 0) then -1 else 0

theorem basis_cell (slot : Nat) : basis slot slot = 1 := by simp [basis, writeBasis]

/-- Successful constructors of stored affine rows. A later allocation may
enlarge the used prefix without changing any earlier stored coefficient. -/
inductive Built : Nat → Row → Prop
  | const (used : Nat) (n : Int) : Built used (constant n)
  | var (used slot : Nat) (assigned : slot ≤ used) : Built used (basis slot)
  | grow (h : Built n r) (later : n ≤ m) : Built m r
  | scale (h : Built n r) (k : Int) : Built n (fun j => r j * k)
  | plus (ha : Built n a) (hb : Built n b) : Built n (fun j => a j + b j)
  | minus (ha : Built n a) (hb : Built n b) : Built n (fun j => a j - b j)
  | offset (h : Built n r) (c : Int) : Built n (fun j => if j = 0 then c else r j)
  | reduce (h : Built n r) (k : Int) : Built n (fun j => r j / k)
  | minimum (h : Built n r) : Built n (fun j => mostNegative (r j))
  | complement (h : Built n r) : Built n (fun j => if j = 0 then -1 - r j else -(r j))

theorem unused_zero (h : Built used r) : ∀ j, used < j → r j = 0 := by
  induction h with
  | const =>
    intro j hj
    rw [constant, if_neg (by omega)]
    rfl
  | var _ slot assigned =>
    intro j hj
    change (if j = slot then 1 else constant 0 j) = 0
    rw [if_neg (by omega), constant, if_neg (by omega)]
    rfl
  | grow _ later ih => intro j hj; exact ih j (by omega)
  | scale _ _ ih | reduce _ _ ih => intro j hj; simp [ih j hj]
  | plus _ _ ha hb | minus _ _ ha hb => intro j hj; simp [ha j hj, hb j hj]
  | offset _ _ ih =>
    intro j hj
    simp only [if_neg (show j ≠ 0 from by omega), ih j hj]
  | complement _ ih =>
    intro j hj
    simp only [if_neg (show j ≠ 0 from by omega), ih j hj, Int.neg_zero]
  | minimum _ ih => intro j hj; simp [mostNegative, strictSign, ih j hj]

/-- Reconstruct a storage-row derivation from the finite used coordinates.
This supplies the scheduler's structured atom-row premise. -/
theorem built_of_support (r : Row) (used : Nat) (zero : ∀ j, used < j → r j = 0) :
    Built used r := by
  have truncate (k : Nat) : Built k (fun j => if j ≤ k then r j else 0) := by
    induction k with
    | zero =>
      have equal : (fun j : Nat => if j ≤ 0 then r j else 0) = constant (r 0) := by
        funext j; cases j <;> simp [constant,clearTail]
      rw [equal]; exact Built.const 0 (r 0)
    | succ n ih =>
      have prior := ih.grow (show n ≤ n+1 by omega)
      have column := Built.var (n+1) (n+1) (Nat.le_refl _)
      have add := prior.plus (column.scale (r (n+1)))
      have equal : (fun j => if j ≤ n+1 then r j else 0) =
          (fun j => (if j ≤ n then r j else 0) + basis (n+1) j * r (n+1)) := by
        funext j
        simp only [basis,writeBasis,↓reduceIte,constant,
          clearTail]
        by_cases eq : j = n+1
        · subst j; simp [show ¬ n+1 ≤ n by omega]
        · by_cases le : j ≤ n
          · simp [le,eq,show j ≤ n+1 by omega]
          · simp [le,eq,show ¬j ≤ n+1 by omega]
      rw [equal]; exact add
  have eq : (fun j => if j ≤ used then r j else 0) = r := by
    funext j; by_cases h : j ≤ used <;> simp [h]
    exact (zero j (by omega)).symm
  rw [← eq]; exact truncate used

theorem omitted_coefficients (raw : Branches) (used width : Nat)
    (formed : ∀ b ∈ raw, ∀ r ∈ b, Built used r) :
    ∀ b ∈ raw, ∀ r ∈ b, ∀ j ∈ List.range' 1 width, kept used j = false → r j = 0 := by
  intro b hb r hr j _ discarded
  exact unused_zero (formed b hb r hr) j (by simpa [kept] using discarded)

theorem stored_value (slots : Entries) (width : Nat) (r storage : Row)
    (layout : dense slots) (fits : slots.length ≤ width) (formed : Built slots.length r) :
    value (TranslateRoots.projected (columns slots) r) ((columns slots).map storage) =
      value r ((List.range' 1 width).map storage) := by
  apply TranslateRoots.compact_value _ _ _ (kept slots.length) _ (projection_order slots width layout fits)
  intro j _ discarded
  exact unused_zero formed j (by simpa [kept] using discarded)

end NativeProof.StorageColumns
