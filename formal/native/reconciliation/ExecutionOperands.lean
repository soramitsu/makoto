import Std

/-!
Value preservation for primary decoder fields entering Arm execution calls.
GMP operators use their mathematical integer contracts. The C path keeps
the low mask, sign test, complement, subtraction and signed conversion.
All fields are functions of a common word, indexed by offset and width.
-/

namespace NiuePay.ExecutionOperands
set_option autoImplicit false

def safeRshift (x n : Nat) : Nat := if n ≥ 64 then 0 else x >>> n

def pack (w x : Nat) : Nat := x &&& safeRshift (2^64-1) (64-w)

def signRead (w x : Nat) : Int :=
  if w = 0 then 0
  else
    let k := w - 1
    if x.testBit k then ((x ^^^ 2^k : Nat) : Int) - ((2^k : Nat) : Int) else x

def fits (x : Int) : Prop := -(2^63) ≤ x ∧ x < 2^63

instance (x : Int) : Decidable (fits x) := inferInstanceAs (Decidable (_ ∧ _))

def getSigned (x : Int) : Option Int := if fits x then some x else none

theorem low_mask (w : Nat) (bound : w ≤ 64) :
    safeRshift (2^64-1) (64-w) = 2^w-1 := by
  by_cases empty : w = 0
  · simp [safeRshift,empty]
  rw [safeRshift,if_neg (by omega)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  exact decide_eq_decide.mpr (by omega)

theorem packed (w x : Nat) (bound : w ≤ 64) :
    pack w x = (BitVec.ofNat w x).toNat := by
  rw [pack,low_mask w bound,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat]

theorem clear_sign (n x : Nat) (bound : x < 2^(n+1)) (on : x.testBit n = true) :
    x ^^^ 2^n = x - 2^n := by
  have limit : x / 2^n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n),Nat.mul_comm]
    rw [Nat.pow_succ] at bound
    exact bound
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at on
  have high : x / 2^n = 1 := by rwa [Nat.mod_eq_of_lt limit] at on
  have upper : (x ^^^ 2^n) / 2^n = 0 := by
    rw [Nat.xor_div_two_pow,high,Nat.div_self (Nat.two_pow_pos n),Nat.xor_self]
  have h := Nat.mod_add_div (x ^^^ 2^n) (2^n)
  rw [Nat.xor_mod_two_pow,Nat.mod_self,Nat.xor_zero,upper,Nat.mul_zero,Nat.add_zero] at h
  have y := Nat.mod_add_div x (2^n)
  rw [high,Nat.mul_one] at y
  omega

theorem signed_value {w : Nat} (x : BitVec w) :
    signRead w x.toNat = x.toInt := by
  cases w with
  | zero => exact (BitVec.toInt_zero_length x).symm
  | succ n =>
    have ms : x.msb = x.toNat.testBit n := by
      rw [BitVec.msb_eq_getLsbD_last]
      rfl
    rw [signRead,if_neg (by omega),BitVec.toInt_eq_msb_cond,ms]
    simp only [Nat.add_sub_cancel]
    cases h : x.toNat.testBit n with
    | false => simp
    | true =>
      have hin := x.isLt
      have high : 2^n ≤ x.toNat := by
        rw [← ms,BitVec.msb_eq_decide,decide_eq_true_eq] at h
        exact h
      rw [if_pos rfl,if_pos rfl,clear_sign n x.toNat hin h,Nat.pow_succ]
      omega

theorem unsigned_range {w : Nat} (x : BitVec w) (small : w ≤ 32) :
    fits x.toNat := by
  have e := Nat.pow_le_pow_right (n:=2) (by decide) small
  have hx := x.isLt
  unfold fits
  omega

theorem signed_range {w : Nat} (x : BitVec w) (small : w ≤ 32) :
    fits x.toInt := by
  have e := Nat.pow_le_pow_right (n:=2) (by decide) small
  have hx := x.isLt
  rw [BitVec.toInt_eq_msb_cond]
  unfold fits
  split <;> omega

def sailField (signed : Bool) (w x : Nat) : Int :=
  let b := BitVec.ofNat w x
  if signed then b.toInt else b.toNat

def machineField (signed : Bool) (w x : Nat) : Option Int :=
  let b := pack w x
  getSigned (if signed then signRead w b else b)

theorem field_eq (signed : Bool) (w x : Nat) (small : w ≤ 32) :
    machineField signed w x = some (sailField signed w x) := by
  simp only [machineField,sailField,packed w x (by omega),signed_value]
  cases signed
  · exact if_pos (unsigned_range _ small)
  · exact if_pos (signed_range _ small)

#print axioms low_mask
#print axioms packed
#print axioms clear_sign
#print axioms signed_value
#print axioms unsigned_range
#print axioms signed_range
#print axioms field_eq

/-- The opcode is common at dispatch. The C field is first masked in the
    selector and then packed again by the conversion in the decoder. -/
structure Field where
  low : Nat
  width : Nat
  positive : 0 < width
  inWord : low + width ≤ 32

def slice (f : Field) (word : Nat) : BitVec f.width :=
  BitVec.ofNat f.width (word / 2^f.low)

def selected (f : Field) (word : Nat) : Nat := pack f.width (word >>> f.low)

theorem selected_eq (f : Field) (word : Nat) :
    selected f word = (slice f word).toNat := by
  have bound := f.inWord
  rw [selected,packed _ _ (by omega),Nat.shiftRight_eq_div_pow,slice]

theorem decode_field (f : Field) (word : Nat) (signed : Bool) :
    machineField signed f.width (selected f word) =
      some (if signed then (slice f word).toInt else ((slice f word).toNat : Int)) := by
  have bound := f.inWord
  rw [field_eq _ _ _ (by omega),selected_eq,sailField,BitVec.ofNat_toNat]
  simp

inductive Pieces where
  | field (f : Field)
  | literal (width value : Nat) (fits : value < 2^width)
  | join (a b : Pieces)

def Pieces.width : Pieces → Nat
  | .field f => f.width
  | .literal w _ _ => w
  | .join a b => a.width + b.width

def Pieces.read (word : Nat) : (p : Pieces) → BitVec p.width
  | .field f => slice f word
  | .literal w n _ => BitVec.ofNat w n
  | .join a b => a.read word ++ b.read word

def Pieces.run (word : Nat) : Pieces → Option Nat
  | .field f => some (selected f word)
  | .literal _ n _ => some n
  | .join a b => do
    let x ← a.run word
    let y ← b.run word
    if b.width < 64 then some (((x <<< b.width) ||| y) % 2^64) else none

theorem assembled (word : Nat) (p : Pieces) (ok : p.width ≤ 32) :
    p.run word = some (p.read word).toNat := by
  induction p with
  | field f => exact congrArg some (selected_eq f word)
  | literal w n h =>
    change some n = some (BitVec.ofNat w n).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  | join a b l r =>
    have bound : a.width+b.width ≤ 32 := ok
    have valid : b.width < 64 := by omega
    have lt64 : (a.read word ++ b.read word).toNat < 2^64 :=
      Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Pieces.run,l (by omega),r (by omega)]
    simp only [Option.bind_some,Option.bind_eq_bind,valid,↓reduceIte]
    change some (((a.read word).toNat <<< b.width ||| (b.read word).toNat) % 2^64)
         = some (a.read word ++ b.read word).toNat
    rw [← BitVec.toNat_append,Nat.mod_eq_of_lt lt64]

theorem joined_value (word : Nat) (p : Pieces) (ok : p.width ≤ 32) (signed : Bool) :
    (p.run word).bind (machineField signed p.width) =
      some (if signed then (p.read word).toInt else ((p.read word).toNat : Int)) := by
  rw [assembled word p ok]
  change machineField _ _ _ = _
  rw [field_eq _ _ _ ok,sailField,BitVec.ofNat_toNat]
  simp

def scaleAmount (f : Field) (word base : Nat) : Option Int := do
  let amount ← machineField false f.width (selected f word)
  if 0 ≤ amount ∧ amount < 64 then getSigned (base <<< amount.toNat : Nat) else none

theorem scaled (f : Field) (word base : Nat) (size : f.width ≤ 4) (bound : base ≤ 64) :
    scaleAmount f word base = some ((base * 2^(slice f word).toNat : Nat) : Int) := by
  have small : (slice f word).toNat < 16 :=
    Nat.lt_of_lt_of_le (slice f word).isLt (Nat.pow_le_pow_right (by decide) size)
  have enough : base * 2^(slice f word).toNat ≤ 64 * 2^16 :=
    Nat.mul_le_mul bound (Nat.pow_le_pow_right (by decide) (by omega))
  have hfit : fits ((base * 2^(slice f word).toNat : Nat) : Int) := by unfold fits; omega
  rw [scaleAmount,decode_field]
  simp only [Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
  change (if 0 ≤ ((slice f word).toNat : Int) ∧ ((slice f word).toNat : Int) < 64 then
      getSigned (base <<< ((slice f word).toNat : Int).toNat : Nat) else none) = _
  rw [if_pos (by omega),Int.toNat_natCast,Nat.shiftLeft_eq,getSigned,if_pos hfit]

structure Part where
  field : Field
  start : Nat
  width : Nat
  positive : 0 < width
  bound : start + width ≤ field.width

def part (p : Part) (word : Nat) : BitVec p.width :=
  BitVec.ofNat p.width ((slice p.field word).toNat / 2^p.start)

def subword (p : Part) (word : Nat) : Nat :=
  pack p.width (selected p.field word >>> p.start)

theorem subword_eq (p : Part) (word : Nat) :
    subword p word = (part p word).toNat := by
  have h := p.bound
  have b := p.field.inWord
  rw [part,subword,selected_eq,Nat.shiftRight_eq_div_pow,packed _ _ (by omega)]

theorem part_value (p : Part) (word : Nat) :
    machineField false p.width (subword p word) = some ((part p word).toNat : Int) := by
  have h := p.bound
  have b := p.field.inWord
  rw [field_eq _ _ _ (by omega),subword_eq,sailField,BitVec.ofNat_toNat]
  simp

def bump (f : Field) (word n : Nat) : Option Int := do
  let x ← machineField false f.width (selected f word)
  return x+n

theorem increment_fits (x n : Nat) (hx : x < 2^32) (hn : n ≤ 64) :
    fits ((x : Int)+(n : Int)) := by
  constructor <;> omega

theorem bump_eq (f : Field) (word n : Nat) (bound : n ≤ 64) :
    bump f word n = some (((slice f word).toNat : Int)+(n : Int)) ∧
      fits (((slice f word).toNat : Int)+(n : Int)) := by
  have size : f.width ≤ 32 := Nat.le_trans (Nat.le_add_left _ _) f.inWord
  have hi := Nat.pow_le_pow_right (n:=2) (by decide) size
  have good := increment_fits _ n (Nat.lt_of_lt_of_le (slice f word).isLt hi) bound
  refine ⟨?_,good⟩
  rw [bump,decode_field]
  simp

inductive Slot where
  | integer (signed : Bool) (f : Field)
  | joined (signed : Bool) (p : Pieces) (ok : p.width ≤ 32)
  | shift (base : Nat) (f : Field) (small : f.width ≤ 4) (bound : base ≤ 64)
  | increment (f : Field) (n : Nat) (bound : n ≤ 64)
  | partVal (p : Part)
  | partTest (equal : Bool) (p : Part) (literal : Nat)
  | branch (equal : Bool) (f : Field) (literal yes no : Nat) (y : yes < 2^63) (n : no < 2^63)
  | enumVal (kind : String) (ordinal : Nat)
  | bits (f : Field)
  | test (equal : Bool) (f : Field) (literal : Nat)
  | boolVal (value : Bool)
  | constant (n : Nat) (bound : n < 2^63)
  | unit
  | other

inductive Argument (α : Type) where
  | number (n : Int)
  | boolVal (b : Bool)
  | word (width value : Nat)
  | tag (kind : String) (ordinal : Nat)
  | unit
  | other (x : α)

variable {α : Type}

def source (word : Nat) (fallback : α) : Slot → Argument α
  | .integer signed f =>
    let b := slice f word
    .number (if signed then b.toInt else (b.toNat : Int))
  | .joined signed p _ =>
    let b := p.read word
    .number (if signed then b.toInt else (b.toNat : Int))
  | .shift n f _ _ => .number ((n * 2^(slice f word).toNat : Nat) : Int)
  | .increment f n _ => .number (((slice f word).toNat : Int) + (n : Int))
  | .partVal p => .number (part p word).toNat
  | .partTest equal p n =>
    .boolVal (if equal then decide ((part p word).toNat = n)
              else decide ((part p word).toNat ≠ n))
  | .branch equal f n y z _ _ =>
    .number ((if decide ((slice f word).toNat = n) = equal then y else z : Nat) : Int)
  | .enumVal k n => .tag k n
  | .bits f => .word f.width (slice f word).toNat
  | .test equal f n =>
    .boolVal (if equal then decide ((slice f word).toNat = n)
              else decide ((slice f word).toNat ≠ n))
  | .boolVal value => .boolVal value
  | .constant n _ => .number n
  | .unit => .unit
  | .other => .other fallback

def target (word : Nat) (fallback : α) : Slot → Option (Argument α)
  | .integer signed f => Argument.number <$> machineField signed f.width (selected f word)
  | .joined signed p _ => Argument.number <$> (p.run word).bind (machineField signed p.width)
  | .shift n f _ _ => Argument.number <$> scaleAmount f word n
  | .increment f n _ => Argument.number <$> (bump f word n).bind getSigned
  | .partVal p => Argument.number <$> machineField false p.width (subword p word)
  | .partTest equal p n => some (.boolVal (if equal then decide (subword p word = n)
                                           else decide (subword p word ≠ n)))
  | .branch equal f n y z _ _ =>
    if (if equal then decide (selected f word = n) else decide (selected f word ≠ n)) then
      Argument.number <$> getSigned y
    else Argument.number <$> getSigned z
  | .enumVal k n => some (.tag k n)
  | .bits f => some (.word f.width (selected f word))
  | .test equal f n => some (.boolVal (if equal then decide (selected f word = n)
                                       else decide (selected f word ≠ n)))
  | .boolVal value => some (.boolVal value)
  | .constant n _ => Argument.number <$> getSigned n
  | .unit => some .unit
  | .other => some (.other fallback)

theorem narrows (x : Int) (h : fits x) :
    (some x).bind getSigned = some x := by simp [getSigned,h]

theorem one_slot (word : Nat) (left right : α) (s : Slot)
    (agree : s = .other → left = right) :
    target word right s = some (source word left s) := by
  cases s with
  | integer sign f => simp [target,decode_field,source]
  | joined sign p ok => simp [target,joined_value _ _ ok,source]
  | shift n f sm b => simp [target,scaled _ _ _ sm b,source]
  | increment f n b =>
    obtain ⟨val,safe⟩ := bump_eq f word n b
    rw [target,val,narrows _ safe]
    rfl
  | partVal p => simp [target,part_value,source]
  | partTest eq p n => simp [target,subword_eq,source]
  | branch eq f n y z byes bno =>
    have hy : fits y := by unfold fits; omega
    have hz : fits z := by unfold fits; omega
    cases eq <;> by_cases h : (slice f word).toNat = n <;>
      simp [target,source,selected_eq,h,hy,hz,getSigned]
  | bits f => simp [target,source,selected_eq]
  | test eq f n => simp [target,source,selected_eq]
  | constant n hn =>
    have good : fits n := by unfold fits; omega
    simp [target,source,getSigned,good]
  | other => rw [agree rfl]; rfl
  | _ => rfl

def sailCall (word : Nat) (external : Nat → α) (i : Nat) : List Slot → List (Argument α)
  | [] => []
  | s::ss => source word (external i) s :: sailCall word external (i+1) ss

def cCall (word : Nat) (external : Nat → α) (i : Nat) :
    List Slot → Option (List (Argument α))
  | [] => some []
  | s::ss => do
    let first ← target word (external i) s
    let rest ← cCall word external (i+1) ss
    return first :: rest

/-- At unmodeled positions require equality of incoming argument values.
    The index is the ordinal in the original call, including modeled positions. -/
def Agreement (left right : Nat → α) (i : Nat) : List Slot → Prop
  | [] => True
  | s::ss => (s = .other → left i = right i) ∧ Agreement left right (i+1) ss

theorem ordered (ss : List Slot) (word : Nat) (left right : Nat → α) (i : Nat)
    (agree : Agreement left right i ss) :
    cCall word right i ss = some (sailCall word left i ss) := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    rw [Agreement] at agree
    rw [cCall,one_slot word _ _ _ agree.1,ih _ agree.2]
    rfl

theorem closed (ss : List Slot) (word : Nat) (left right : Nat → α) (i : Nat)
    (complete : Slot.other ∉ ss) :
    cCall word right i ss = some (sailCall word left i ss) := by
  apply ordered
  induction ss generalizing i with
  | nil => trivial
  | cons s ss ih =>
    simp only [List.mem_cons,not_or] at complete
    exact ⟨fun he => False.elim (complete.1 he.symm),ih _ complete.2⟩

def noOther : List Slot → Bool
  | [] => true
  | .other :: _ => false
  | _ :: rest => noOther rest

theorem noOther_iff (ss : List Slot) : noOther ss = true ↔ Slot.other ∉ ss := by
  induction ss with
  | nil => simp [noOther]
  | cons s ss ih => cases s <;> simp [noOther,ih]

#print axioms selected_eq
#print axioms decode_field
#print axioms assembled
#print axioms joined_value
#print axioms scaled
#print axioms subword_eq
#print axioms part_value
#print axioms increment_fits
#print axioms bump_eq
#print axioms narrows
#print axioms one_slot
#print axioms ordered
#print axioms closed
#print axioms noOther_iff

end NiuePay.ExecutionOperands
