
namespace @0@
def wrapper (n d : Nat) (q : Pair) : List (List Bool × Trace) := @1@
def leaf (n d : Pair) : List (List Bool × Trace) := @2@
theorem wrapper_table (n d : Nat) (q : Pair) : wrapper n d q = pairs n d q := rfl
theorem leaf_table (n d : Pair) : leaf n d = leaves n d := rfl
#print axioms wrapper_table
#print axioms leaf_table
