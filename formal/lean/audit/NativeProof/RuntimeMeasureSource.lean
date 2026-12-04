-- Generated from the reference interpreter's descends and both call sites.
namespace NativeProof.RuntimeMeasure

def walk : List Int → List Int → Bool
  | o :: os, n :: ns =>
    if n ≠ o then decide (n < o ∧ 0 ≤ o)
    else walk os ns
  | _, _ => false

def loopCheck (old new : List Int) := walk old new
def callCheck (old new : List Int) := walk old new

end NativeProof.RuntimeMeasure
