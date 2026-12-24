import Std

/- Primitive width operations for the integer projections.  The Sail side uses
   sized bit vectors.  The runtime side uses residues and integer operations,
   including negative inputs and intermediate widths above 64. -/
namespace NiuePay.ConcreteScalar

structure Words where
  cast : Nat → Int → Nat
  signed : Nat → Int → Int
  add : Nat → Int → Int → Nat
  inv : Nat → Int → Nat
  band : Nat → Int → Int → Nat
  bor : Nat → Int → Int → Nat
  bxor : Nat → Int → Int → Nat
  cat : Nat → Nat → Int → Int → Nat
  slice : Nat → Nat → Int → Nat
  lsl : Nat → Int → Nat → Nat
  lsr : Nat → Int → Nat → Nat
  asr : Nat → Int → Nat → Int
  ror : Nat → Int → Nat → Nat

def vectors : Words where
  cast w x := (BitVec.ofInt w x).toNat
  signed w x := (BitVec.ofInt w x).toInt
  add w x y := (BitVec.ofInt w x + BitVec.ofInt w y).toNat
  inv w x := (~~~BitVec.ofInt w x).toNat
  band w x y := (BitVec.ofInt w x &&& BitVec.ofInt w y).toNat
  bor w x y := (BitVec.ofInt w x ||| BitVec.ofInt w y).toNat
  bxor w x y := (BitVec.ofInt w x ^^^ BitVec.ofInt w y).toNat
  cat a b x y := (BitVec.ofInt a x ++ BitVec.ofInt b y).toNat
  slice lo w x := ((BitVec.ofInt (lo+w) x).extractLsb' lo w).toNat
  lsl w x n := (BitVec.ofInt w x <<< n).toNat
  lsr w x n := (BitVec.ofInt w x >>> n).toNat
  asr w x n := ((BitVec.ofInt w x).sshiftRight n).toInt
  ror w x n := ((BitVec.ofInt w x).rotateRight n).toNat

def residue (w : Nat) (x : Int) := (x % ↑(2^w : Nat)).toNat

def decode (w : Nat) (x : Int) : Int :=
  let u := residue w x
  if 2*u < 2^w then u else ↑u - ↑(2^w : Nat)

def integers : Words where
  cast := residue
  signed := decode
  add w x y := (residue w x + residue w y) % 2^w
  inv w x := 2^w - 1 - residue w x
  band w x y := residue w x &&& residue w y
  bor w x y := residue w x ||| residue w y
  bxor w x y := residue w x ^^^ residue w y
  cat a b x y := (residue a x <<< b) ||| residue b y
  slice lo w x := (residue (lo+w) x >>> lo) % 2^w
  lsl w x n := (residue w x <<< n) % 2^w
  lsr w x n := residue w x >>> n
  asr w x n := decode w x >>> n
  ror w x n := let u := residue w x
               (u >>> (n%w)) ||| ((u <<< (w-n%w)) % 2^w)

theorem widthAgreement : vectors = integers := by
  simp only [vectors, integers, BitVec.toInt_sshiftRight]
  simp only [decode, residue,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_and, BitVec.toNat_or,
    BitVec.toNat_xor, BitVec.toNat_append, BitVec.extractLsb'_toNat,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_rotateRight,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
  rfl

#print axioms widthAgreement
end NiuePay.ConcreteScalar
