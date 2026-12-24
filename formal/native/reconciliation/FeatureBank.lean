import Std

/-! Model of the in-place Boolean vector path. Each Feature value is
identified by its declaration position. Slot 258 is outside the enum. -/
namespace NiuePay.FeatureBank
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev Bank := Nat → Bool
abbrev Feature := Fin 258

def seek (i : Nat) : Nat → Nat → Nat
  | 0, base => base
  | left+1, base => if i = base then base else seek i left (base+1)

theorem scan (i left base : Nat) (lo : base ≤ i) (hi : i ≤ base + left) :
    seek i left base = i := by
  induction left generalizing base with
  | zero => rw [seek]; omega
  | succ n ih =>
    rw [seek]
    split
    · omega
    · exact ih _ (by omega) (by omega)

/-- The last case in the emitted match is unconditional. -/
theorem exhaustive (i : Feature) : seek i.val 257 0 = i.val :=
  scan _ _ _ (Nat.zero_le _) (by have := i.isLt; omega)

/-- Model only the nonnegative, exactly representable conversion path
from signed 64 bits through sail_int and unsigned long to int. -/
def slot (n : Nat) : Option Nat :=
  if n < 2^63 then
    let m := n % 2^64
    if m < 2^31 ∧ m < 259 then some m else none
  else none

theorem in_range {i : Nat} (h : i < 259) : slot i = some i := by
  simp [slot, show i < 2^63 by omega, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    show i < 2^31 by omega, h]

def write (a : Bank) (i : Nat) (v : Bool) : Option Bank := do
  let j ← slot i
  return fun k => if k = j then v else a k

def block (a r : Bank) (base : Nat) : Nat → Option Bank
  | 0 => some a
  | n+1 => do
    let t ← block a r base n
    write t (base+n) (r (base+n))

def segment (a r : Bank) (base n : Nat) : Bank :=
  fun i => if base ≤ i ∧ i < base + n then r i else a i

/-- From any valid backing store, every prefix has exactly the
specified writes. In particular start-up needs no initial bit values. -/
theorem written (a r : Bank) (base n : Nat) (fits : base+n ≤ 258) :
    block a r base n = some (segment a r base n) := by
  induction n with
  | zero =>
    rw [block]
    congr 1
    funext i
    simp [segment,show ¬(base ≤ i ∧ i < base) by omega]
  | succ n ih =>
    rw [block,ih (by omega)]
    simp only [Option.bind_some,Option.bind_eq_bind,write,
      in_range (show base+n < 259 by omega),pure]
    congr 1
    funext i
    unfold segment
    by_cases eq : i = base+n
    · subst i
      simp [show base ≤ base + n ∧ base + n < base + (n+1) by omega]
    · simp only [if_neg eq,show (base ≤ i ∧ i < base + (n+1)) = (base ≤ i ∧ i < base + n) by
          apply propext; omega]

def program (a r : Bank) (clear : Bool) : Option Bank := do
  let t ← block a r 0 258
  if clear then block t (fun _ => false) 4 4 else some t

def sail (a r : Bank) (clear : Bool) : Bank :=
  fun k => if k < 258 then
      if clear ∧ 4 ≤ k ∧ k ≤ 7 then false else r k
    else a k

theorem initialized (a r : Bank) (clear : Bool) :
    program a r clear = some (sail a r clear) := by
  unfold program
  rw [written _ _ _ _ (by decide)]
  simp only [Option.bind_eq_bind,Option.bind_some,written _ _ 4 4 (by decide)]
  cases clear <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;> funext k
  · simp [segment,sail]
  · simp only [segment,sail,true_and, Nat.zero_le, Nat.zero_add]
    by_cases lt : k < 258
    · simp only [if_pos lt, show (4 ≤ k ∧ k < 4+4) = (4 ≤ k ∧ k ≤ 7) by
          apply propext; omega]
    · simp [lt,show ¬ (4 ≤ k ∧ k < 4+4) by omega]

theorem spare (a r : Bank) (clear : Bool) :
    (program a r clear).map (· 258) = some (a 258) := by
  rw [initialized]
  rfl

def get (a : Bank) (f : Feature) : Option Bool := do
  let i ← slot (seek f.val 257 0)
  return a i

theorem lookup (a : Bank) (f : Feature) : get a f = some (a f.val) := by
  unfold get
  rw [exhaustive,in_range (Nat.lt_succ_of_lt f.isLt)]
  rfl

theorem query (a r : Bank) (clear : Bool) (f : Feature) :
    ((program a r clear).bind (fun t => get t f)) =
    some (if clear ∧ 4 ≤ f.val ∧ f.val ≤ 7 then false else r f.val) := by
  rw [initialized,Option.bind_some,lookup]
  simp [sail,f.isLt]

example : slot 259 = none := by decide
example : seek 258 257 0 = 257 := by decide

#print axioms scan
#print axioms exhaustive
#print axioms in_range
#print axioms written
#print axioms initialized
#print axioms spare
#print axioms lookup
#print axioms query
end NiuePay.FeatureBank
