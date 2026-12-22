import RegisterSlice
namespace NiuePay.RegisterSlice
set_option autoImplicit false

def splitValue (a b y : Nat) := mask a &&& (y >>> b)

theorem split_bits {a b : Nat} (small : a ≤ 64) (y i : Nat) :
    (splitValue a b y).testBit i = (decide (i < a) && y.testBit (b+i)) := by
  rw [splitValue, mask_eq _ small, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight]

theorem join {a b t : Nat} (low : b < 2^t) :
    ((a <<< t) ||| b) = 2^t * a + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add _ low]
  by_cases h : i < t
  · simp [h,show ¬i ≥ t by omega]
  · simp [h,high_zero low (show t ≤ i by omega),show i ≥ t by omega]

structure Layout where
  width : Nat
  head : Span
  tail : Option Span
  deriving DecidableEq

def Layout.valid (l : Layout) : Prop :=
  l.head.ok l.width ∧ ∀ b, l.tail = some b →
    b.ok l.width ∧ (b.hi < l.head.lo ∨ l.head.hi < b.lo) ∧
    l.head.size + b.size ≤ 64 ∧ l.width ≤ 64

def Layout.test (l : Layout) : Bool :=
  decide (l.head.ok l.width) && match l.tail with
    | none => true
    | some b => decide (b.ok l.width ∧ (b.hi < l.head.lo ∨ l.head.hi < b.lo) ∧
        l.head.size + b.size ≤ 64 ∧ l.width ≤ 64)

theorem test_iff (l : Layout) : l.test = true ↔ l.valid := by
  cases h : l.tail <;> simp [Layout.test,Layout.valid,h]

def Layout.size (l : Layout) := l.head.size + (l.tail.map Span.size).getD 0

def sailRead (l : Layout) (x : Nat) :=
  match l.tail with
  | none => slice l.head x
  | some b => 2^b.size * slice l.head x + slice b x

def generatedRead (l : Layout) (x : Nat) :=
  let high := get l.width l.head x
  match l.tail with
  | none => high
  | some b => ((high <<< b.size) ||| get l.width b x) % 2^64

def generatedWrite (l : Layout) (x y : Nat) :=
  match l.tail with
  | none => update l.width l.head x y
  | some b =>
    let high := splitValue l.head.size b.size y
    let low := splitValue b.size 0 y
    update l.width b (update l.width l.head x high) low

def sailBit (l : Layout) (x y i : Nat) :=
  match l.tail with
  | none => inserted l.head x y i
  | some b =>
    if l.head.lo ≤ i ∧ i ≤ l.head.hi then y.testBit (b.size + (i - l.head.lo))
    else inserted b x y i

theorem read (l : Layout) (h : l.valid) (x : Nat) :
    generatedRead l x = sailRead l x ∧ sailRead l x < 2^l.size ∧ l.size ≤ 64 := by
  unfold generatedRead sailRead Layout.size
  rw [get_eq h.1]
  cases he : l.tail with
  | none => exact ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos l.head.size), h.1.2.2.2⟩
  | some b =>
    obtain ⟨ok, _, fit, _⟩ := h.2 b he
    have blo : slice b x < 2^b.size := Nat.mod_lt _ (Nat.two_pow_pos _)
    have bhi : slice l.head x < 2^l.head.size := Nat.mod_lt _ (Nat.two_pow_pos _)
    have whole : 2^b.size * slice l.head x + slice b x < 2^(l.head.size + b.size) := by
      rw [Nat.add_comm l.head.size, Nat.pow_add]
      have bound := Nat.mul_le_mul_left (2^b.size) bhi
      rw [Nat.mul_succ] at bound
      omega
    simp only [get_eq ok,join blo,Nat.mod_eq_of_lt (bound_change whole fit)]
    exact ⟨trivial,whole,fit⟩

theorem write (l : Layout) (h : l.valid) (x y : Nat) (small : x < 2^l.width) :
    generatedWrite l x y < 2^l.width ∧
      ∀ i, (generatedWrite l x y).testBit i = sailBit l x y i := by
  unfold generatedWrite sailBit
  cases he : l.tail with
  | none => exact update_eq h.1 small y
  | some b =>
    obtain ⟨ok, disjoint, _, _⟩ := h.2 b he
    have high := update_eq h.1 small (splitValue l.head.size b.size y)
    have low := update_eq ok high.1 (splitValue b.size 0 y)
    refine ⟨low.1, fun i => ?_⟩
    dsimp only
    rw [low.2 i, inserted, high.2, inserted, inserted, split_bits ok.2.2.2,
        split_bits h.1.2.2.2, Nat.zero_add]
    by_cases ha : l.head.lo ≤ i ∧ i ≤ l.head.hi
    · have ha' : i - l.head.lo < l.head.size := by unfold Span.size; omega
      have hb : ¬ (b.lo ≤ i ∧ i ≤ b.hi) := by omega
      simp [ha,ha',hb]
    · by_cases hb : b.lo ≤ i ∧ i ≤ b.hi
      · have hb' : i - b.lo < b.size := by unfold Span.size; omega
        simp [ha,hb,hb']
      · simp [ha,hb]

structure Entry where
  name : String
  setter : Bool
  layout : Layout

def Entry.correct (e : Entry) : Prop :=
  e.layout.valid ∧
  if e.setter then
    ∀ x y, x < 2^e.layout.width → generatedWrite e.layout x y < 2^e.layout.width ∧
      ∀ i, (generatedWrite e.layout x y).testBit i = sailBit e.layout x y i
  else
    ∀ x, generatedRead e.layout x = sailRead e.layout x ∧
      sailRead e.layout x < 2^e.layout.size ∧ e.layout.size ≤ 64

theorem rows (xs : List Entry) (pass : xs.all (fun e => e.layout.test) = true) :
    ∀ e ∈ xs, e.correct := by
  intro e he
  have h := (test_iff _).mp (List.all_eq_true.mp pass e he)
  refine ⟨h,?_⟩
  split
  · exact write _ h
  · exact read _ h

#print axioms split_bits
#print axioms join
#print axioms read
#print axioms write
#print axioms rows
end NiuePay.RegisterSlice
