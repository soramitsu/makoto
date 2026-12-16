import audit.NativeProof.AxiomCheck

/-!
The scalar and pointer sizes come from the target ABI. For aggregates the
ABI places a field at the first aligned offset after the previous field,
then rounds the final size up to the strictest alignment. These functions
use natural numbers, independently of the interpreter's u64 intermediates.
-/
namespace NativeProof.LayoutArithmetic

structure Layout where
  size : Nat
  align : Nat
  deriving DecidableEq, Repr

def fit (l : Layout) : Option Layout :=
  if l.size < 2 ^ 64 then some l else none

def pad (n alignment : Nat) : Nat :=
  let a := max 1 alignment
  (n + (a - 1)) / a * a

theorem pad_ge (n a : Nat) : n ≤ pad n a := by
  have h := Nat.lt_div_mul_add (a := n + (max 1 a - 1)) (b := max 1 a) (by omega)
  simp only [pad]
  omega

theorem pad_aligned (n a : Nat) : max 1 a ∣ pad n a :=
  Nat.dvd_mul_left _ _

theorem pad_least (n a k : Nat) (enough : n ≤ k) (aligned : max 1 a ∣ k) :
    pad n a ≤ k := by
  obtain ⟨q, rfl⟩ := aligned
  rw [Nat.mul_comm] at enough ⊢
  have h : (n + (max 1 a - 1)) / max 1 a < q + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ h)

/-- The remainder calculation in checked_next_multiple_of, before overflow. -/
def roundUp (n alignment : Nat) : Nat :=
  let a := max 1 alignment
  if n % a = 0 then n else n + (a - n % a)

theorem round_eq (n alignment : Nat) : roundUp n alignment = pad n alignment := by
  let a := max 1 alignment
  have h : 0 < a := by unfold a; omega
  have div := Nat.div_add_mod n a
  rw [Nat.mul_comm] at div
  have rem := Nat.mod_lt n h
  change (if n % a = 0 then n else n + (a - n % a)) = (n + (a - 1)) / a * a
  split
  · rw [Nat.div_eq_of_lt_le (k := n / a) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)]
    omega
  · rw [Nat.div_eq_of_lt_le (k := n / a + 1)
          (by rw [Nat.add_mul, Nat.one_mul]; omega)
          (by simp only [Nat.add_mul, Nat.one_mul]; omega),
        Nat.add_mul, Nat.one_mul]
    omega

def field (r x : Layout) : Layout :=
  ⟨pad r.size x.align + x.size, max r.align x.align⟩

def arm (u x : Layout) : Layout := ⟨max u.size x.size, max u.align x.align⟩

def finish (l : Layout) : Layout := ⟨pad (max 1 l.size) l.align, l.align⟩

def abiRecord (xs : List Layout) : Layout := finish (xs.foldl field ⟨0, 1⟩)
def abiUnion (xs : List Layout) : Layout := finish (xs.foldl arm ⟨1, 1⟩)
def abiArray (l : Layout) (n : Nat) : Layout := ⟨l.size * n, l.align⟩

/-- Every intermediate offset, end and tail padding is checked separately.
An absent input corresponds to an unrepresentable child, never an empty field. -/
def checkedField (r x : Layout) : Option Layout :=
  let off := roundUp r.size x.align
  if off < 2 ^ 64 then fit ⟨off + x.size, max r.align x.align⟩ else none

def checkedFinish (l : Layout) : Option Layout :=
  fit ⟨roundUp (max 1 l.size) l.align, l.align⟩

def step (f : Layout → Layout → Option Layout) (r x : Option Layout) : Option Layout :=
  r.bind fun u => x.bind (f u)

def checkedRecord (xs : List (Option Layout)) : Option Layout :=
  (xs.foldl (step checkedField) (some ⟨0, 1⟩)).bind checkedFinish

def checkedUnion (xs : List (Option Layout)) : Option Layout :=
  (xs.foldl (step fun u x => some (arm u x)) (some ⟨1, 1⟩)).bind checkedFinish

def checkedArray (x : Option Layout) (n : Nat) : Option Layout :=
  x.bind fun l => fit ⟨l.size * n, l.align⟩

theorem step_field (r x : Layout) :
    step checkedField (fit r) (fit x) = fit (field r x) := by
  have h := pad_ge r.size x.align
  simp only [step, fit, field]
  split <;> split <;> simp only [Option.bind_some, Option.bind_none]
  · simp only [checkedField, round_eq, fit]
    split
    · rfl
    · rw [if_neg (by omega)]
  all_goals rw [if_neg (by omega)]

theorem step_arm (r x : Layout) :
    step (fun u l => some (arm u l)) (fit r) (fit x) = fit (arm r x) := by
  simp only [step, fit, arm]
  split <;> split <;> simp only [Option.bind_some, Option.bind_none]
  · rw [if_pos (by omega)]
  all_goals rw [if_neg (by omega)]

private theorem fold_eq (f : Layout → Layout → Layout) (g : Layout → Layout → Option Layout)
    (correct : ∀ r x, step g (fit r) (fit x) = fit (f r x)) (xs : List Layout) (r : Layout) :
    (xs.map fit).foldl (step g) (fit r) = fit (xs.foldl f r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, correct, ih]

theorem finish_eq (r : Layout) : (fit r).bind checkedFinish = fit (finish r) := by
  have h := pad_ge (max 1 r.size) r.align
  unfold fit
  split
  · simp only [Option.bind_some, checkedFinish, round_eq, finish, fit]
  · rw [Option.bind_none, if_neg (by unfold finish; simp only; omega)]

theorem record_eq (xs : List Layout) : checkedRecord (xs.map fit) = fit (abiRecord xs) := by
  unfold checkedRecord abiRecord
  rw [show some (Layout.mk 0 1) = fit ⟨0, 1⟩ from rfl, fold_eq _ _ step_field, finish_eq]

theorem union_eq (xs : List Layout) : checkedUnion (xs.map fit) = fit (abiUnion xs) := by
  unfold checkedUnion abiUnion
  rw [show some (Layout.mk 1 1) = fit ⟨1, 1⟩ from rfl, fold_eq _ _ step_arm, finish_eq]

theorem array_eq (l : Layout) (n : Nat) (h : 0 < n) :
    checkedArray (fit l) n = fit (abiArray l n) := by
  unfold checkedArray fit
  split
  · rfl
  · have := Nat.le_mul_of_pos_right l.size h
    rw [Option.bind_none, if_neg (by unfold abiArray; simp only; omega)]

theorem finish_pos (l : Layout) : 0 < (finish l).size :=
  Nat.lt_of_lt_of_le (by omega : 0 < max 1 l.size) (pad_ge _ _)

theorem record_pos (xs : List Layout) : 0 < (abiRecord xs).size := finish_pos _
theorem union_pos (xs : List Layout) : 0 < (abiUnion xs).size := finish_pos _

/-- The emitter skips empty alternatives. The interpreter includes their
one-byte sentinel in its maximum, which already starts at one. -/
theorem union_skip_empty (xss : List (List Layout)) :
    abiUnion ((xss.filter fun xs => !xs.isEmpty).map abiRecord) =
    abiUnion (xss.map abiRecord) := by
  suffices ∀ r : Layout, 1 ≤ r.size → 1 ≤ r.align →
      ((xss.filter fun xs => !xs.isEmpty).map abiRecord).foldl arm r =
      (xss.map abiRecord).foldl arm r from congrArg finish (this ⟨1, 1⟩ (by decide) (by decide))
  induction xss with
  | nil => intros; rfl
  | cons xs xss ih =>
    intro r hs ha
    cases xs with
    | nil =>
      have small : arm r (abiRecord []) = r := by
        change Layout.mk (max r.size 1) (max r.align 1) = r
        rw [Nat.max_eq_left hs, Nat.max_eq_left ha]
      simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
        if_false, List.map_cons, List.foldl_cons, small]
      exact ih r hs ha
    | cons x xs =>
      simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, if_true, List.map_cons, List.foldl_cons]
      apply ih <;> simp only [arm] <;> omega

run_cmd do
  checkNativeProofAxioms ``pad_least
  checkNativeProofAxioms ``pad_aligned
  checkNativeProofAxioms ``pad_ge
  checkNativeProofAxioms ``round_eq
  checkNativeProofAxioms ``array_eq
  checkNativeProofAxioms ``record_eq
  checkNativeProofAxioms ``union_eq
  checkNativeProofAxioms ``union_skip_empty
  checkNativeProofAxioms ``record_pos
  checkNativeProofAxioms ``union_pos

end NativeProof.LayoutArithmetic
