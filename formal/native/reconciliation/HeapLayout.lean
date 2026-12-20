import HeapSafety

/-! Certificate checker for one Sail heap snapshot. Input rows are in the
monitor's order. Extra permutation indices suggest an address order and
an allocation ID order. The finite checks establish coverage, separation
of the complete reserved ranges, and unique IDs without assuming that
either suggested order is correct. -/
namespace NiuePay.HeapLayout
open HeapSafety
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The nine original unsigned 64-bit words occupy the low 576 bits.
The following five 16-bit indices are auxiliary witnesses. -/
structure Table where
  count : Nat
  high : Nat
  raw : Nat → Nat

def field (w i : Nat) := (w >>> (64*i)) % 2^64

def unpack (w : Nat) : Region :=
  ⟨field w 0, field w 1, field w 2, field w 3, field w 4, field w 5,
   field w 6, field w 7, field w 8⟩

def row (t : Table) (i : Nat) := unpack (t.raw i)
def aux (t : Table) (i k : Nat) := (t.raw i >>> (576+16*k)) % 65536
def regions (t : Table) := (List.range t.count).map (row t)

def rank (t : Table) (ids : Bool) (i : Nat) := aux t i (if ids then 2 else 0)
def order (t : Table) (ids : Bool) (k : Nat) := aux t k (if ids then 3 else 1)
def atRank (t : Table) (ids : Bool) (k : Nat) := row t (order t ids k)
def lower (ids : Bool) (r : Region) := if ids then r.id else r.base
def upper (ids : Bool) (r : Region) := if ids then r.id+1 else r.base+r.size

def sorted (t : Table) (ids : Bool) (i : Nat) : Bool :=
  decide (rank t ids i < t.count ∧ order t ids (rank t ids i) = i ∧
    order t ids i < t.count ∧
    (i+1 < t.count → upper ids (atRank t ids i) ≤ lower ids (atRank t ids (i+1))))

/-- Children point to an earlier containing header, one-based as in
the snapshot. Kind tags strictly increase along each chain. -/
def Child (t : Table) (i : Nat) (r : Region) : Prop :=
  let p := row t (r.parent-1)
  0 < r.parent ∧ r.parent ≤ i ∧ p.owner = r.owner ∧ p.kind < r.kind ∧
  16 ≤ p.bytes ∧ r.id > 1391 ∧
  (r.kind = 2 → r.bytes = 16) ∧
  (r.kind = 3 → r.bytes % 8 = 0) ∧
  (r.kind = 2 ∨ r.kind = 3 → r.alignment = 8) ∧
  r.start = r.base ∧ r.bytes = r.size

instance (t : Table) (i : Nat) (r : Region) : Decidable (Child t i r) := by
  unfold Child; dsimp only; infer_instance

def Root (i : Nat) (r : Region) : Prop :=
  r.kind = 0 ∧ r.owner = i ∧ r.id = i+1 ∧ r.parent = 0 ∧
  r.start = r.base ∧ r.bytes = r.size
instance (i : Nat) (r : Region) : Decidable (Root i r) := by unfold Root; infer_instance

def checked (t : Table) (i : Nat) : Bool :=
  let r := row t i
  decide (Good r ∧ r.id ≤ t.high ∧
    (if i < 1391 then Root i r else Child t i r)) &&
    (sorted t false i && sorted t true i)

def all (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && all p k

def accept (t : Table) : Bool :=
  decide (1391 ≤ t.count ∧ t.count < 65536 ∧ t.high < 2^64) && all (checked t) t.count

variable {t : Table} {i j k : Nat} {x y : Region}

theorem every {p : Nat → Bool} {n : Nat} (ok : all p n = true)
    (lt : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,first⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · exact ih first earlier
    · exact last

theorem extent (ok : accept t = true) :
    1391 ≤ t.count ∧ t.count < 65536 ∧ t.high < 2^64 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem membership : x ∈ regions t ↔ ∃ i, i < t.count ∧ row t i = x := by
  simp only [regions,List.mem_map,List.mem_range]

theorem entry (ok : accept t = true) (hi : i < t.count) :
    Good (row t i) ∧ (row t i).id ≤ t.high ∧
    (if i < 1391 then Root i (row t i) else Child t i (row t i)) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (every (Bool.and_eq_true_iff.mp ok).2 hi)).1

theorem ordering (ok : accept t = true) (hi : i < t.count) (ids : Bool) :
    rank t ids i < t.count ∧ order t ids (rank t ids i) = i ∧
    order t ids i < t.count ∧
    (i+1 < t.count → upper ids (atRank t ids i) ≤ lower ids (atRank t ids (i+1))) := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (every (Bool.and_eq_true_iff.mp ok).2 hi)).2
  cases ids
  · exact of_decide_eq_true h.1
  · exact of_decide_eq_true h.2

private theorem monotone (ok : accept t = true) (ids : Bool) (lt : i < j) (hj : j < t.count) :
    upper ids (atRank t ids i) ≤ lower ids (atRank t ids j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := ordering ok (show j < t.count by omega) ids
    have adjacent := h.2.2.2 hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · have mid : lower ids (atRank t ids j) ≤ upper ids (atRank t ids j) := by
        cases ids <;> simp [lower,upper]
      exact Nat.le_trans (ih earlier (by omega)) (Nat.le_trans mid adjacent)
    · exact adjacent

theorem compare (ok : accept t = true) (hx : x ∈ regions t) (hy : y ∈ regions t)
    (ne : x ≠ y) (ids : Bool) :
    upper ids x ≤ lower ids y ∨ upper ids y ≤ lower ids x := by
  obtain ⟨i,hi,rfl⟩ := membership.mp hx
  obtain ⟨j,hj,rfl⟩ := membership.mp hy
  obtain ⟨ri,oi,_⟩ := ordering ok hi ids
  obtain ⟨rj,oj,_⟩ := ordering ok hj ids
  rcases Nat.lt_trichotomy (rank t ids i) (rank t ids j) with first | same | last
  · left
    simpa only [atRank,oi,oj] using monotone ok ids first rj
  · rw [same,oj] at oi
    subst j
    exact (ne rfl).elim
  · right
    simpa only [atRank,oi,oj] using monotone ok ids last ri

theorem valid (ok : accept t = true) : Valid (regions t) := by
  constructor
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := membership.mp hr
    exact (entry ok hi).1
  · intro a ha b hb ne
    exact compare ok ha hb ne false
  · intro a ha b hb eq
    apply Classical.byContradiction
    intro ne
    have h := compare ok ha hb ne true
    simp [upper,lower,eq] at h; omega

theorem roots (ok : accept t = true) (hi : i < 1391) :
    row t i ∈ regions t ∧ Root i (row t i) := by
  have hi' := Nat.lt_of_lt_of_le hi (extent ok).1
  exact ⟨membership.mpr ⟨i,hi',rfl⟩, by simpa only [if_pos hi] using (entry ok hi').2.2⟩

theorem origin (ok : accept t = true) (hx : x ∈ regions t) :
    row t x.owner ∈ regions t ∧ Root x.owner (row t x.owner) ∧
      (x.kind = 0 → x = row t x.owner) := by
  have h := roots ok ((valid ok).fits x hx).1
  refine ⟨h.1,h.2,?_⟩
  intro static
  obtain ⟨i,hi,rfl⟩ := membership.mp hx
  have a := (entry ok hi).2.2
  split at a
  · rw [a.2.1]
  · unfold Child at a; dsimp only at a; omega

theorem parent (ok : accept t = true) (hi : i < t.count) (dyn : 1391 ≤ i) :
    ∃ j, j < i ∧ (row t i).parent = j+1 ∧ (row t j).owner = (row t i).owner ∧
    (row t j).kind < (row t i).kind ∧ 16 ≤ (row t j).bytes := by
  have h := (entry ok hi).2.2
  rw [if_neg (by omega)] at h
  unfold Child at h
  dsimp only at h
  exact ⟨(row t i).parent-1,by omega,by omega,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem reserved (ok : accept t = true) (hx : x ∈ regions t) :
    x.start = x.base ∧ x.bytes = x.size := by
  obtain ⟨i,hi,rfl⟩ := membership.mp hx
  have h := (entry ok hi).2.2
  split at h
  · exact h.2.2.2.2
  · exact h.2.2.2.2.2.2.2.2.2

theorem bound (ok : accept t = true) (hx : x ∈ regions t) : x.id ≤ t.high := by
  obtain ⟨i,hi,rfl⟩ := membership.mp hx
  exact (entry ok hi).2.1

#print axioms every
#print axioms extent
#print axioms membership
#print axioms entry
#print axioms ordering
#print axioms compare
#print axioms valid
#print axioms roots
#print axioms origin
#print axioms parent
#print axioms reserved
#print axioms bound
end NiuePay.HeapLayout
