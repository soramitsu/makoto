import Makoto.Proof.Seq
import Makoto.V2

namespace NativeProof.WellFormedTypes

inductive Word where
  | u8 | u16 | u32 | u64 | usize | i8 | i16 | i32 | i64 | u128 | i128
  deriving DecidableEq

/-- Expand a successfully resolved declaration to its fields or base.
Each payload field carries a discriminant test and its resolved projection.
Erased wrappers retain a distinct shape for the byte slice test. -/
inductive Shape : Type → Type 1 where
  | unrestricted (α : Type) : Shape α
  | natural : Shape Int
  | machine (w : Word) : Shape Int
  | refined (base : Shape α) (predicate : α → Prop) : Shape α
  | array [Inhabited α] (elem : Shape α) (size : Nat) : Shape (List α)
  | slice [Inhabited α] (elem : Shape α) : Shape (List α)
  | seq [Inhabited α] (elem : Shape α) : Shape (List α)
  | map (key : Shape α) (value : Shape β) : Shape (α → Option β)
  | set (elem : Shape α) : Shape (α → Bool)
  | option (elem : Shape α) : Shape (Option α)
  | field (project : σ → α) (elem : Shape α) (otherFields : Shape σ) : Shape σ
  | erased (elem : Shape α) : Shape α
  | vector [Inhabited α] (elem : Shape α) : Shape (Makoto.V2.Vec α)
  | payload (active : σ → Bool) (project : σ → α) (elem : Shape α) (rest : Shape σ) : Shape σ

/-- Ukehi gives BigInt the case of MathInt and BigUint the case of MathNat.
Neither has a machine bound. -/
abbrev bigInt : Shape Int := .unrestricted Int
abbrev bigUint : Shape Int := .natural

def isWord {α} (t : Shape α) (w : Word) : Bool := match t with
  | .machine m => decide (m = w)
  | _ => false

end NativeProof.WellFormedTypes
