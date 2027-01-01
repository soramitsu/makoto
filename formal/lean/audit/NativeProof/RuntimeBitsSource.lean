-- The other word operations of the model. They were lifted from the Rust
-- interpreter at revision 48cecfbf. HostWord.lean proves that toolchain/interp
-- computes the same results.
namespace NativeProof.RuntimeBits

def divide (a b : Int) : Option Int := if b = 0 then none else some (Int.tdiv a b)
def shift (a b : Int) : Option Int :=
  if b < 0 ∨ b ≥ 64 then none else some (a >>> b.toNat)
def wrongShift (a b : Int) : Option Int :=
  if b < 0 ∨ b ≥ 64 then none else some (a <<< b.toNat)

/-- Unsigned extraction through the as-u128 cast and the low target mask. -/
def bits (a : Int) : Nat := (a % (2^128 : Int)).toNat &&& (2^64-1)

/-- Unsigned-to-signed widening, followed by target rem_euclid as in wrap. -/
def fromBits (x : Nat) : Int :=
  let y : Nat := x &&& (2^64-1)
  let signed : Int := if y < 2^127 then (y : Int) else (y : Int) - 2^128
  signed % 2^64

def mask (a b : Int) : Int := fromBits (bits a &&& bits b)
end NativeProof.RuntimeBits
