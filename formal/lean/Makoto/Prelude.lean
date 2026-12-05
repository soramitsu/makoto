/-!
# Makoto logic prelude

The **trusted** definitions that fix the meaning of Makoto's specification vocabulary in the
logic (`kotowari/04-verification.md` §3, appendix `kotowari/A1-logic-encoding.md`).

Rules for this file:

* definitions only — no theorems, no tactics, no automation (those live in the untrusted proof
  library under `Makoto/Proof/`);
* Lean core only, and nothing from the forbidden-construct list of
  `kotowari/06-bootstrap.md` §3 (this file is scanned for those tokens, so it does not spell
  them out);
* every function is total, and its behaviour outside the domain a Makoto source program may
  use it on is fixed here, identically for every verifier. Source uses are guarded by
  well-definedness obligations, so no proof may depend on those off-domain values.

A change to this file changes the prelude digest and therefore every goal digest.
-/

namespace Makoto

/-- `2 ^ k` for a non-negative shift count `k`; returns `1` for negative `k`, which no source
program produces. -/
def pow2 (k : Int) : Int := 2 ^ k.toNat

/-- Read an `n`-bit vector back as an integer: two's complement if `signed`, else unsigned. -/
def ofBits (signed : Bool) {n : Nat} (b : BitVec n) : Int :=
  if signed then b.toInt else (b.toNat : Int)

/-- Bitwise `&` on the `n`-bit two's-complement representations of `x` and `y`. -/
def band (n : Nat) (signed : Bool) (x y : Int) : Int :=
  ofBits signed (BitVec.ofInt n x &&& BitVec.ofInt n y)

/-- Bitwise `|` on the `n`-bit two's-complement representations of `x` and `y`. -/
def bor (n : Nat) (signed : Bool) (x y : Int) : Int :=
  ofBits signed (BitVec.ofInt n x ||| BitVec.ofInt n y)

/-- Bitwise `^` on the `n`-bit two's-complement representations of `x` and `y`. -/
def bxor (n : Nat) (signed : Bool) (x y : Int) : Int :=
  ofBits signed (BitVec.ofInt n x ^^^ BitVec.ofInt n y)

/-- The Boolean value of a proposition, for a specification Boolean stored in data.
Classical: it does not compute. -/
noncomputable def toBool (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

/-! ## Sequences

`Seq<T>`, arrays and slices are all `List` of the element carrier. Positions are integers. -/

namespace Seq

variable {α : Type}

/-- Length, as an integer. -/
def len (s : List α) : Int := (s.length : Int)

/-- Element at position `i`; the carrier default outside `0 ≤ i < len s`. -/
def get [Inhabited α] (s : List α) (i : Int) : α :=
  if 0 ≤ i then s.getD i.toNat default else default

/-- Replace the element at position `i`; `s` unchanged outside `0 ≤ i < len s`. -/
def update (s : List α) (i : Int) (v : α) : List α :=
  if 0 ≤ i then s.set i.toNat v else s

/-- The half-open range `[a, b)`; clipped to the sequence outside `0 ≤ a ≤ b ≤ len s`. -/
def subrange (s : List α) (a b : Int) : List α :=
  (s.drop a.toNat).take (b.toNat - a.toNat)

/-- Append one element. -/
def push (s : List α) (v : α) : List α := s ++ [v]

/-- Concatenation. -/
def concat (s t : List α) : List α := s ++ t

/-- The empty sequence. -/
def empty : List α := []

end Seq

end Makoto
