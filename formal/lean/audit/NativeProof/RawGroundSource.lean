-- Generated from Ukehi's Op declaration and the short-circuit arms of Eval::eval.
namespace NativeProof.RawGround
inductive Infix where
  | add | sub | mul | div | mod | eq | ne | lt | le | gt | ge | and | or | imp | iff
  deriving DecidableEq
def short : Infix → Bool → Option Bool
  | .and, false => some false
  | .imp, false => some true
  | .or, true => some true
  | _, _ => none
end NativeProof.RawGround
