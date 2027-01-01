-- The word model that the proofs about the arithmetic checker use. It was
-- lifted from the Rust interpreter at revision 48cecfbf. HostWord.lean proves
-- that toolchain/interp computes the same results.
namespace NativeProof.RuntimeWord

inductive Op where | add | sub | mul deriving DecidableEq

def execute (op : Op) (a b : Int) : Option Int :=
  match op with
  | .add => (if (0 ≤ (a + b)) then (if ((a + b) ≤ 18446744073709551615) then some (a + b) else none) else none)
  | .sub => (if (0 ≤ (a - b)) then (if ((a - b) ≤ 18446744073709551615) then some (a - b) else none) else none)
  | .mul => (if (-2^127 ≤ (a * b) ∧ (a * b) < 2^127) then (if (0 ≤ (a * b)) then (if ((a * b) ≤ 18446744073709551615) then some (a * b) else none) else none) else none)

def hostSafe (op : Op) (a b : Int) : Prop :=
  match op with
  | .add => (-2^127 ≤ (a + b) ∧ (a + b) < 2^127)
  | .sub => (-2^127 ≤ (a - b) ∧ (a - b) < 2^127)
  | .mul => True

inductive Relation where | lt | le | gt | ge deriving DecidableEq

def ordered (op : Relation) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)

def equalValue (neg same : Bool) : Bool := if neg then !same else same

def mutatedEquality (neg same : Bool) : Bool := if neg then !same else !same

def mutatedAdd (a b : Int) : Option Int := (if (0 ≤ (a - b)) then (if ((a - b) ≤ 18446744073709551615) then some (a - b) else none) else none)

end NativeProof.RuntimeWord
