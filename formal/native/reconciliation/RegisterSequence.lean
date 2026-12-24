import RegisterRoundTrip
import RegisterTable
/-! Sequence arbitrary table operations selected by their previous results. -/
namespace NiuePay.RegisterSlice
set_option autoImplicit false

/-- Arithmetic replacement of the middle digits of a source register. -/
def replace (r : Span) (x y : Nat) :=
  2^r.lo * (2^r.size * (x / 2^(r.lo+r.size)) + y % 2^r.size) + x % 2^r.lo

def sailWrite (l : Layout) (x y : Nat) :=
  match l.tail with
  | none => replace l.head x y
  | some b => replace b (replace l.head x (y / 2^b.size)) y

theorem arithmetic (r : Span) (h : r.lo ≤ r.hi) (x y i : Nat) :
    (replace r x y).testBit i = inserted r x y i := by
  rw [replace, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos _)),
      Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt y (Nat.two_pow_pos _)),
      Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,inserted]
  by_cases below : i < r.lo
  · simp [below,show ¬r.lo ≤ i by omega]
  · rw [if_neg below]
    by_cases inside : i ≤ r.hi
    · have fit : i-r.lo < r.size := by unfold Span.size; omega
      simp [fit,show r.lo ≤ i by omega,inside]
    · have above : ¬i-r.lo < r.size := by unfold Span.size; omega
      rw [if_neg above,if_neg (by omega),
          show i-r.lo-r.size+(r.lo+r.size) = i by omega]

theorem sail_write_bit (l : Layout) (h : l.valid) (x y i : Nat) :
    (sailWrite l x y).testBit i = sailBit l x y i := by
  unfold sailWrite sailBit
  cases he : l.tail with
  | none => exact arithmetic _ h.1.1 _ _ _
  | some b =>
    obtain ⟨ok, sep, _, _⟩ := h.2 b he
    dsimp only
    rw [arithmetic _ ok.1,inserted,arithmetic _ h.1.1,inserted,
        Nat.testBit_div_two_pow,inserted]
    by_cases hit : l.head.lo ≤ i ∧ i ≤ l.head.hi
    · rw [if_neg (show ¬ (b.lo ≤ i ∧ i ≤ b.hi) by omega), if_pos hit, if_pos hit,
          Nat.add_comm (i - l.head.lo)]
    · rw [if_neg hit,if_neg hit]

abbrev Bank (α : Type) := α → Nat

structure Op (α : Type) where
  key : α
  field : Entry
  input : Nat

abbrev Policy (α : Type) := List (Option Nat) → Option (Op α)

variable {α : Type}

def Legal (width : α → Nat) (choose : Policy α) : Prop :=
  ∀ history op, choose history = some op →
    (∃ page ∈ inventory, op.field ∈ page) ∧
    op.field.layout.width = width op.key

def Fits (width : α → Nat) (s : Bank α) : Prop := ∀ r, s r < 2^(width r)

def action [DecidableEq α] (c : Bool) (op : Op α) (s : Bank α) : Option Nat × Bank α :=
  let l := op.field.layout
  let x := s op.key
  if op.field.setter then
    let y := if c then generatedWrite l x op.input else sailWrite l x op.input
    (none, fun key => if key = op.key then y else s key)
  else
    (some (if c then generatedRead l x else sailRead l x),s)

def execute [DecidableEq α] (c : Bool) (choose : Policy α) :
    Nat → Bank α → List (Option Nat) → List (Option Nat) × Bank α
  | 0,s,hist => (hist,s)
  | n+1,s,hist =>
    match choose hist with
    | none => (hist,s)
    | some op =>
      let (v,t) := action c op s
      execute c choose n t (v::hist)

theorem single [DecidableEq α] {width : α → Nat} {s : Bank α} (fit : Fits width s)
    (op : Op α) (mem : ∃ p ∈ inventory, op.field ∈ p)
    (same : op.field.layout.width = width op.key) :
    action true op s = action false op s ∧ Fits width (action true op s).2 := by
  obtain ⟨p,hp,he⟩ := mem
  obtain ⟨valid, correct⟩ := covered p hp op.field he
  have old : s op.key < 2^op.field.layout.width := same.symm ▸ fit op.key
  cases h : op.field.setter with
  | false =>
    simp only [h,Bool.false_eq_true,↓reduceIte] at correct
    simp only [action,h,Bool.false_eq_true,↓reduceIte,(correct (s op.key)).1]
    exact ⟨trivial,fit⟩
  | true =>
    simp only [h,↓reduceIte] at correct
    obtain ⟨bound,bits⟩ := correct (s op.key) op.input old
    have eq : generatedWrite op.field.layout (s op.key) op.input =
        sailWrite op.field.layout (s op.key) op.input := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [bits,sail_write_bit _ valid]
    simp only [action,h,Bool.false_eq_true,↓reduceIte,← eq]
    refine ⟨trivial,fun k => ?_⟩
    dsimp only
    split
    · subst k; exact same ▸ bound
    · exact fit k

/-- The policy sees the entire history in reverse order, with none for a
write. It can terminate at any point and may revisit overlapping fields.
The final equality includes the complete register bank at every fuel. -/
theorem all_prefixes [DecidableEq α] (width : α → Nat) (choose : Policy α)
    (legal : Legal width choose) (n : Nat) (s : Bank α) (fit : Fits width s)
    (history : List (Option Nat)) :
    execute true choose n s history = execute false choose n s history ∧
    Fits width (execute true choose n s history).2 := by
  induction n generalizing s history with
  | zero => exact ⟨rfl,fit⟩
  | succ n ih =>
    cases pick : choose history with
    | none => simp only [execute,pick]; exact ⟨trivial,fit⟩
    | some op =>
      obtain ⟨mem,same⟩ := legal history op pick
      obtain ⟨agree,small⟩ := single fit op mem same
      simp only [execute,pick,← agree]
      exact ih _ small _

#print axioms arithmetic
#print axioms sail_write_bit
#print axioms single
#print axioms all_prefixes
end NiuePay.RegisterSlice
