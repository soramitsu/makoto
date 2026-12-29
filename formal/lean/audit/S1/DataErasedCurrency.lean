import DataErasedMeaning
import DataErasedMoneyProof
import DataErasedDecimalRows
import DataErasedVarintRender

/-! Mathematical meanings for the nine specification functions used
    by the decimal formatter. The integer recurrences include empty
    and out-of-bounds inputs. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Currency
open Schema Little
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6800000

def Digit (x : Image) : Prop := 48 ≤ x.num ∧ x.num ≤ 57

def Digits (xs : Bytes) (l h : Int) : Prop :=
  h ≤ l ∨ ((0 ≤ l ∧ h ≤ xs.length) ∧ ∀ i : Int, l ≤ i ∧ i < h → Digit (cell xs i))

def decode (xs : Bytes) (l h : Int) : Int :=
  if h ≤ l then 0 else if l < 0 ∨ h > xs.length then 0
  else decode xs l (h-1)*10 + ((cell xs (h-1)).num - 48)
termination_by (h-l).toNat
decreasing_by omega

open Classical in
noncomputable def count (xs : Bytes) (n : Int) : Int :=
  if n ≤ 0 then 0 else
    let p := count xs (n-1)
    if (n ≤ xs.length ∧ p = n-1) ∧ Digit (cell xs (n-1)) then n else p
termination_by n.toNat
decreasing_by omega

/- The success branch of the source definition returns its second
    argument verbatim, even when evaluated on an untyped image. -/
open Classical in
noncomputable def counted (xs : Bytes) (n : Image) : Image :=
  if n.num ≤ 0 then .int 0 else
    let p := count xs (n.num-1)
    if (n.num ≤ xs.length ∧ p = n.num-1) ∧ Digit (cell xs (n.num-1)) then n else .int p

theorem countInt (xs : Bytes) (n : Int) : counted xs (.int n) = .int (count xs n) := by
  rw [count]
  simp only [counted,Image.numInt]
  split
  · rfl
  split <;> rfl

def Formed (xs : Bytes) : Prop :=
  let p := count xs xs.length
  ((1 ≤ p ∧ p ≤ xs.length) ∧ (cell xs 0 ≠ .int 48 ∨ p = 1)) ∧
    (p = xs.length ∨ (((cell xs p = .int 46 ∧ p+2 ≤ xs.length) ∧ xs.length ≤ p+3) ∧
      Digits xs (p+1) xs.length))

noncomputable def amount (xs : Bytes) : Int :=
  let p := count xs xs.length
  let f := xs.length-p-1
  let suffix := decode xs (p+1) xs.length
  decode xs 0 p * 100 + (if f ≤ 0 then 0 else if f = 1 then suffix*10 else suffix)

def Accepted (xs : Bytes) : Prop :=
  (Formed xs ∧ 0 < amount xs) ∧ amount xs ≤ 340282366920938463463374607431768211455

def Canonical (xs : Bytes) : Prop :=
  Accepted xs ∧ (xs.length : Int) = count xs xs.length+3

noncomputable def interpret : Nat → List Image → Image
  | 0,[n] => judged (Digit n)
  | 1,[s,l,h] => judged (Digits s.children l.num h.num)
  | 2,[s,l,h] => .int (decode s.children l.num h.num)
  | 3,[s,n] => counted s.children n
  | 4,[s] => judged (Formed s.children)
  | 5,[s] => .int (amount s.children)
  | 6,[s] => judged (Accepted s.children)
  | 7,[s] => judged (Canonical s.children)
  | 8,[n] => .int (Decimal.width n.num)
  | _,_ => .unit

noncomputable abbrev money : Meaning where
  value := interpret
  truth i xs := (interpret i xs).yes

attribute [local instance] money
abbrev Rule := {q : Interleaved.Table.Shapes.Pattern // q.Valid}

theorem widthOnly : Same Decimal.decimal money (· == 8) := by
  intro i yes
  simp only [beq_iff_eq] at yes
  subst i
  constructor
  · funext xs
    match xs with
    | [] | [_] | _::_::_ => rfl
  · funext xs
    match xs with
    | [] | [_] | _::_::_ =>
      apply propext
      change False ↔ (interpret 8 _).yes
      simp [interpret,Image.yes,Image.int,Image.unit]

def counting (g : Obligation) := dependsOn (· == 8) g && Decimal.accepts g

theorem digitCount {g : Obligation} {p : Program} (yes : counting g = true) : g.Valid p := by
  obtain ⟨ok,proof⟩ := Bool.and_eq_true_iff.mp yes
  exact transport widthOnly ok (Decimal.valid proof)

#print axioms countInt
#print axioms widthOnly
#print axioms digitCount
end Makoto.S1.Raw.Full.Goal.Erased.Currency
