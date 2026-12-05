-- Generated from the production invocation by runtime_entry.py.
namespace NativeProof.RuntimeEntry

def maxSteps : Nat := 10000000
def maxDepth : Nat := 2000
def step (used limit : Nat) : Option Nat :=
  if used + 1 > limit then none else some (used+1)
def wrongStep (used limit : Nat) : Option Nat :=
  if used + 1 ≥ limit then none else some (used+1)
def enter (depth limit : Nat) : Option Nat :=
  if depth ≥ limit then none else some (depth+1)

end NativeProof.RuntimeEntry
