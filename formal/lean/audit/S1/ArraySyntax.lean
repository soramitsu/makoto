/-! Parameters of a checked call on one fixed byte array. Slots refer to
Core local IDs. The separate temp ordinal recovers the printed binder. -/
namespace Makoto.S1.ArrayCall

inductive Input where
  | size
  | byte
  | box
  deriving DecidableEq

inductive Bound where
  | reg (slot : Nat)
  | lit (n : Nat)
  deriving DecidableEq

structure Cond where
  strict : Bool
  left : Nat
  right : Bound
  deriving DecidableEq

inductive Step where
  | range (dst lo hi t : Nat)
  | index (dst src t : Nat)
  | add (dst src amount t : Nat)
  | sub (dst src amount t : Nat)
  deriving DecidableEq

inductive Arg where
  | byte (src : Nat)
  | box (src : Nat)
  | slice (exclusive : Bool) (slot : Nat)
  | elem (exclusive : Bool) (slot : Nat)
  deriving DecidableEq

inductive Source where
  | value (formal : Nat)
  | get (formal index : Nat)
  | drop (formal owned : Nat)
  | take (owned : Nat)
  deriving DecidableEq

structure Shape where
  n : Nat
  inputs : List (String × Input)
  requires : List Cond
  steps : List Step
  args : List (String × Arg)
  needs : List Nat
  target : Nat
  pos : Nat
  source : Source
  deriving DecidableEq

def Shape.Bounded (s : Shape) :=
  s.n ≤ 65535 ∧ s.pos < 2^64 ∧
  (match s.source with | .get _ i => i < 2^64 | _ => True) ∧
  s.requires.all (fun c => match c.right with
    | .lit n => decide (n < 2^64)
    | .reg .. => true) = true ∧
  s.steps.all (fun step => match step with
    | .add _ _ n _ | .sub _ _ n _ => decide (n < 2^64)
    | _ => true) = true

instance (s : Shape) : Decidable s.Bounded := by
  cases s with
  | mk _ _ _ _ _ _ _ _ source => cases source <;> unfold Shape.Bounded <;> infer_instance

end Makoto.S1.ArrayCall
