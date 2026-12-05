import audit.NativeProof.Weights

namespace NativeProof

def negateRow (r : Row) : Row
  | 0 => -1 - r 0
  | j+1 => -(r (j+1))

theorem negate_value (r : Row) (xs : List Int) : value (negateRow r) xs = -1 - value r xs := by
  have h (col : Nat) : dot (negateRow r) (col+1) xs = -dot r (col+1) xs := by
    induction xs generalizing col with
    | nil => simp [dot]
    | cons x xs ih =>
      simp only [dot, negateRow, Int.neg_mul, ih]; omega
  have hz : dot (negateRow r) 1 xs = -dot r 1 xs := h 0
  simp only [value, negateRow, hz]; omega

/-- In an integer inequality whose variable coefficients share positive
factor g, the constant must round down, including for negative constants. -/
theorem reduce_row (c g k : Int) (hg : 0 < g) : 0 ≤ c + g*k ↔ 0 ≤ c/g+k := by
  have division : -k ≤ c/g ↔ (-k)*g ≤ c := Int.le_ediv_iff_mul_le hg
  rw [Int.neg_mul, Int.mul_comm k g] at division
  omega

theorem opposite_prefix (c d k : Int) (conflict : c + d < 0) :
    ¬ (0 ≤ c + k ∧ 0 ≤ d - k) := by omega

inductive Formula where
  | constant (b : Bool)
  | atom (r : Row)
  | neg (p : Formula)
  | both (p q : Formula)
  | either (p q : Formula)
  | iff (p q : Formula)

def Formula.truth (xs : List Int) : Formula → Bool
  | .constant b => b
  | .atom r => decide (0 ≤ value r xs)
  | .neg p => !p.truth xs
  | .both p q => p.truth xs && q.truth xs
  | .either p q => p.truth xs || q.truth xs
  | .iff p q => p.truth xs == q.truth xs

abbrev Branches := List (List Row)

def product (a b : Branches) : Branches :=
  a.flatMap (fun x => b.map (fun y => x ++ y))

/-- Reference truth-table expansion for the direct fragment. Each row in
a branch is required to be nonnegative at the same assignment. -/
def Formula.branches (want : Bool) : Formula → Branches
  | .constant b => if want == b then [[]] else []
  | .atom r => [[if want then r else negateRow r]]
  | .neg p => p.branches (!want)
  | .both p q => if want then product (p.branches true) (q.branches true)
                          else p.branches false ++ q.branches false
  | .either p q => if want then p.branches true ++ q.branches true
                            else product (p.branches false) (q.branches false)
  | .iff p q => product (p.branches false) (q.branches (!want)) ++
                product (p.branches true) (q.branches want)

def Passes (xs : List Int) (b : List Row) := ∀ r ∈ b, 0 ≤ value r xs

def Covered (xs : List Int) (bs : Branches) := ∃ b ∈ bs, Passes xs b

private theorem leftCover {xs a b} (h : Covered xs a) : Covered xs (a ++ b) := by
  obtain ⟨x, hx, h⟩ := h; exact ⟨x, List.mem_append_left _ hx, h⟩

private theorem rightCover {xs a b} (h : Covered xs b) : Covered xs (a ++ b) := by
  obtain ⟨x, hx, h⟩ := h; exact ⟨x, List.mem_append_right _ hx, h⟩

private theorem andCover {xs a b} (h : Covered xs a) (k : Covered xs b) : Covered xs (product a b) := by
  obtain ⟨x, hx, px⟩ := h
  obtain ⟨y, hy, py⟩ := k
  refine ⟨x++y, List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩, ?_⟩
  intro r hr
  exact (List.mem_append.mp hr).elim (px r) (py r)

theorem covers (f : Formula) (xs : List Int) : Covered xs (f.branches (f.truth xs)) := by
  induction f with
  | constant b => simp [Formula.truth, Formula.branches, Covered, Passes]
  | atom r =>
    by_cases h : 0 ≤ value r xs
    · simp [Formula.truth, Formula.branches, Covered, Passes, h]
    · simp [Formula.truth, Formula.branches, Covered, Passes, h, negate_value]; omega
  | neg p ih => simpa [Formula.truth, Formula.branches] using ih
  | both p q ip iq =>
    cases hp : p.truth xs <;> cases hq : q.truth xs <;>
      simp only [Formula.truth, Formula.branches, hp, hq, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte] at * <;> first | exact leftCover ip | exact rightCover iq | exact andCover ip iq
  | either p q ip iq =>
    cases hp : p.truth xs <;> cases hq : q.truth xs <;>
      simp only [Formula.truth, Formula.branches, hp, hq, Bool.false_or, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte] at * <;> first | exact leftCover ip | exact rightCover iq | exact andCover ip iq
  | iff p q ip iq =>
    cases hp : p.truth xs <;> cases hq : q.truth xs <;>
      simp only [Formula.truth, Formula.branches, hp, hq] at * <;>
      first | exact leftCover (andCover ip iq) | exact rightCover (andCover ip iq)

def encode (rows : WeightedRows) : Wire :=
  rows.map fun p => (p.1, fun j => transport (p.2 j))

theorem decode_encode (rows : WeightedRows) : decoded (encode rows) = rows := by
  induction rows with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨w,r⟩ := p
    change (w,fun j => (transport (r j)).integer) :: decoded (encode rs) = _
    rw [ih]
    simp [transport_exact]

/-- Drop zero-weight rows exactly as the Rust-to-Makoto transport does. -/
def certifies (rows : List Row) (weights : List Nat) (n : Nat) : Bool :=
  weights.length == rows.length &&
    check (encode ((weights.zip rows).filter (fun p => p.1 != 0))) n

theorem certifies_sound (rows : List Row) (weights : List Nat) (xs : List Int)
    (ok : certifies rows weights xs.length = true) : ¬ Passes xs rows := by
  intro hr
  have accepted := (Bool.and_eq_true_iff.mp ok).2
  apply check_sound _ _ accepted
  rw [decode_encode]
  intro p hp
  exact hr p.2 (List.of_mem_zip (List.mem_filter.mp hp).1).2

/-- If every counterexample branch is certified, the source implication
is true at every assignment of the given arity, for arbitrary evidence. -/
theorem implication_sound (premise claim : Formula) (n : Nat)
    (evidence : ∀ b ∈ (Formula.both premise (.neg claim)).branches true,
      ∃ w, certifies b w n = true)
    (xs : List Int) (width : xs.length = n) (assumed : premise.truth xs = true) :
    claim.truth xs = true := by
  cases outcome : claim.truth xs with
  | true => rfl
  | false =>
    have h := covers (.both premise (.neg claim)) xs
    simp only [Formula.truth, assumed, outcome, Bool.not_false, Bool.true_and] at h
    obtain ⟨b, hb, satisfied⟩ := h
    obtain ⟨w, ok⟩ := evidence b hb
    exact False.elim (certifies_sound b w xs (width ▸ ok) satisfied)

end NativeProof
