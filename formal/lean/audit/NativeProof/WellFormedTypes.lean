import Makoto.Proof.Seq

namespace NativeProof.WellFormedTypes

inductive Word where
  | u8 | u16 | u32 | u64 | usize | i8 | i16 | i32 | i64
  deriving DecidableEq

/-- Expand a successfully resolved nominal declaration to its fields or base.
The carrier of each field, refinement predicate and projection is explicit. -/
inductive Shape : Type → Type 1 where
  | unrestricted (α : Type) : Shape α
  | natural : Shape Int
  | machine (w : Word) : Shape Int
  | refined (base : Shape α) (predicate : α → Prop) : Shape α
  | array [Inhabited α] (elem : Shape α) (size : Nat) : Shape (List α)
  | slice [Inhabited α] (elem : Shape α) : Shape (List α)
  | seq [Inhabited α] (elem : Shape α) : Shape (List α)
  | option (elem : Shape α) : Shape (Option α)
  | field (project : σ → α) (elem : Shape α) (otherFields : Shape σ) : Shape σ

def isWord {α} (t : Shape α) (w : Word) : Bool := match t with
  | .machine m => decide (m = w)
  | _ => false

end NativeProof.WellFormedTypes
