import Std

/-! The word operations used by the projected A32 integer bodies.
    The formula for addition computes a separate signed sum. Its
    overflow flag is not the carry-out of the unsigned addition. -/
namespace NiuePay.EffectA32
set_option autoImplicit false

inductive Logic where
  | band | bor | xor | inv

def bitwise {n : Nat} (op : Logic) (x y : BitVec n) : BitVec n :=
  match op with
  | .band => x &&& y
  | .bor => x ||| y
  | .xor => x ^^^ y
  | .inv => ~~~x

def logicS (op : Logic) (x y : Nat) :=
  bitwise op (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)

def logicC (op : Logic) (x y : Nat) :=
  (bitwise op (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).setWidth 32

theorem low32 (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem logical : logicC = logicS := by
  funext op x y
  cases op <;>
    simp only [logicC,logicS,bitwise,BitVec.setWidth_and,BitVec.setWidth_or,
      BitVec.setWidth_xor,BitVec.setWidth_not (show 32 ≤ 64 by decide),low32]

def cutS (lo width : Nat) (x : Int) :=
  (BitVec.ofInt width (x / 2^lo)).toNat

def cutC (lo width : Nat) (x : Int) :=
  ((x / 2^lo) % (2^width)).toNat

theorem slicing : cutC = cutS := by
  funext lo n x
  simp only [cutC,cutS,BitVec.toNat_ofInt,Int.natCast_pow]
  rfl

def signedS (width x : Nat) := (BitVec.ofNat width x).toInt

def signedC (width x : Nat) : Int :=
  let n := x % (2^width)
  if n+n ≥ 2^width then (n : Int) - 2^width else n

theorem signed : signedC = signedS := by
  funext w x
  simp only [signedC,signedS,BitVec.toInt,BitVec.toNat_ofNat,Int.natCast_pow, Nat.two_mul]
  change (if _ then _ - (2 : Int)^w else _) = (if _ then _ else _ - (2 : Int)^w)
  split <;> split <;> omega

def bit (p : Bool) := p.toNat

def addS (x y ci : Nat) : Nat × Nat :=
  let total := x+y+ci
  let s := signedS 32 x + signedS 32 y + ci
  let r := total % 2^32
  let n := bit (r.testBit 31)
  let z := bit (r == 0)
  let c := bit (decide (total ≥ 2^32))
  let v := bit (!(signedS 32 r == s))
  (r, 8*n+4*z+2*c+v)

def addC (x y ci : Nat) : Nat × Nat :=
  let total := x+y+ci
  let s := signedC 32 x + signedC 32 y + ci
  let r := cutC 0 32 total
  let n := bit ((BitVec.ofNat 32 r).getLsbD 31)
  let z := if r == 0 then 1 else 0
  let c := if r == total then 0 else 1
  let v := if signedC 32 r == s then 0 else 1
  (r, ((n*2+z)*2+c)*2+v)

theorem carry (total : Nat) :
    (if total % 2^32 == total then 0 else 1) = bit (decide (total ≥ 2^32)) := by
  by_cases h : total < 2^32
  · simp [Nat.mod_eq_of_lt h,bit,show ¬ total ≥ 2^32 by omega]
  have lt := Nat.mod_lt total (show 0 < 2^32 by decide)
  simp [bit,show total % 2^32 ≠ total by omega,show total ≥ 2^32 by omega]

theorem addition : addC = addS := by
  funext x y ci
  have low (n : Nat) : cutC 0 32 n = n % 2^32 := by
    simp [cutC]
    rw [Int.toNat_emod (by omega) (by decide)]
    rfl
  have nbit (n : Nat) : (BitVec.ofNat 32 n).getLsbD 31 = n.testBit 31 := by
    rw [BitVec.getLsbD_ofNat]
    rfl
  have pos (b : Bool) : (if b then 1 else 0) = bit b := by cases b <;> rfl
  have neg (b : Bool) : (if b then 0 else 1) = bit (!b) := by cases b <;> rfl
  simp only [addC,addS,signed,low,nbit,carry]
  simp only [pos,neg]
  congr 1
  omega

/-- Selector 0 denotes a zero. Selectors 2..33 are the low to high
    data bits. Selector 34 is the carry input. Consecutive six-bit
    digits specify the 32 data outputs followed by the carry output. -/
def pickS (x : Nat) (ci : Bool) (j : Nat) :=
  if j == 34 then ci else decide (j ≥ 2) && (BitVec.ofNat 32 x).getLsbD (j-2)

def pickC (x : Nat) (ci : Bool) (j : Nat) :=
  if j == 34 then ci else decide (j ≥ 2) && ((x % 2^32).testBit (j-2))

theorem selected : pickC = pickS := by
  funext x c j
  have h (k : Nat) : (x % 2^32).testBit k = (BitVec.ofNat 32 x).getLsbD k :=
    BitVec.testBit_toNat (BitVec.ofNat 32 x)
  simp only [pickC,pickS,h]

structure Algebra where
  logic : Logic → Nat → Nat → BitVec 32
  slice : Nat → Nat → Int → Nat
  sign : Nat → Nat → Int
  add : Nat → Nat → Nat → Nat × Nat
  select : Nat → Bool → Nat → Bool
  bank : List Nat

def fromSail (bank : List Nat) : Algebra := ⟨logicS,cutS,signedS,addS,pickS,bank⟩
def fromC (bank : List Nat) : Algebra := ⟨logicC,cutC,signedC,addC,pickC,bank⟩

theorem operations (s c : List Nat) (wiring : c = s) : fromC c = fromSail s := by
  rw [fromC,fromSail,wiring,logical,slicing,signed,addition,selected]

def entry (a : Algebra) (kind amount : Nat) : Nat :=
  if kind < 5 ∧ amount < 256 then a.bank[256*kind+amount]?.getD 0 else 0

def rotate (a : Algebra) (x kind amount ci : Nat) : Nat × Nat :=
  let row := entry a kind amount
  let atBit := fun i => a.select x (ci == 1) ((row >>> (6*i)) % 64)
  ((BitVec.ofBoolListLE ((List.range 32).map atBit)).toNat,bit (atBit 32))

#print axioms low32
#print axioms logical
#print axioms slicing
#print axioms signed
#print axioms carry
#print axioms addition
#print axioms selected
#print axioms operations
end NiuePay.EffectA32
