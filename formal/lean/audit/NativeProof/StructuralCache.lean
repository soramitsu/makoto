import audit.NativeProof.StructuralInternSource
import audit.NativeProof.ScalarConstruction

namespace NativeProof.StructuralIntern
open StructuralInternSource ScalarNodes ScalarConstruction

-- At runtime atoms are ordered finite vectors of signed i128 coefficients.
-- Equality on the raw constructor and all fields is used before any row is
-- interpreted as a function from column indices to mathematical integers.
deriving instance DecidableEq for Node

abbrev Entries (A : Type) := List (Node A × Nat)
structure Arena (A : Type) where
  nodes : Graph A
  entries : Entries A

def lookup [DecidableEq A] (q : Node A) : Entries A → Option Nat
  | [] => none
  | (key,id)::rs => if key = q then some id else lookup q rs

def store [DecidableEq A] (s : Arena A) : Choice A → Arena A × Nat
  | .keep i => (s,i)
  | .node q =>
    match lookup q s.entries with
    | some i => (s,if useHit then i else 0)
    | none =>
      let i := if nextIndex then s.nodes.length else s.nodes.length+1
      (⟨s.nodes ++ [if appendKey then q else .literal false],
        (q, if storeIndex then i else 0) :: s.entries⟩,i)

def insert [DecidableEq A] (s : Arena A) (q : Node A) := store s (choose s.nodes q)

def Indexed [DecidableEq A] (s : Arena A) : Prop :=
  ∀ n i, lookup n s.entries = some i ↔ s.nodes[i]? = some n

def Backward (g : Graph A) : Prop :=
  ∀ i n, g[i]? = some n → ∀ j ∈ refs n, j < i

structure WellFormed [DecidableEq A] (s : Arena A) : Prop where
  indexed : Indexed s
  backwards : Backward s.nodes

def empty (A : Type) : Arena A := ⟨[],[]⟩

theorem empty_good [DecidableEq A] : WellFormed (empty A) := by
  constructor <;> simp [Indexed,Backward,empty,lookup]

end NativeProof.StructuralIntern
