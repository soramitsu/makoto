-- Generated from kernel.rs and makoto-interp by runtime_refinement.py.
namespace NativeProof.RuntimeRefinement

/-- `makoto_interp::Value`, keeping only the Boolean variant distinct. -/
inductive RValue where
  | bool (b : Bool)
  | other

/-- The four variants of `makoto_interp::Outcome`. -/
inductive Outcome where
  | returned (v : RValue)
  | fault
  | limit
  | inconclusive

/-- The final `match run.outcome` of `kernel::check`. -/
def verdict : Outcome → Except Unit Bool
  | (.returned (.bool b)) => .ok b
  | _ => .error ()

end NativeProof.RuntimeRefinement
