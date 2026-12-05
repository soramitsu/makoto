import StartOffset
import Std.Tactic.BVDecide
namespace Norito.Release.StartBits
open StartOffset
PROJECT

def packed (arg a p : BitVec 64) : BitVec 320 :=
  (-1 : BitVec 64) ++ (0 : BitVec 48) ++ (0 : BitVec 8) ++ (if p=0 then (1 : BitVec 8) else 0) ++
  p ++ a ++ ((arg.setWidth 32).setWidth 64)

theorem allBytes (arg a : BitVec 64) (domain : arg.setWidth 32 < (3 : BitVec 32)) :
    let p := offsetValue (arg.setWidth 32) a
    (((native arg a).1 && ((native arg a).2 == packed arg a p)) && (p==0 || decide ((40 : BitVec 64) ≤ p))) = true := by
  dsimp only
  unfold native packed offsetValue
  bv_decide (config := {binaryProofs := false,trimProofs := false})
#print axioms allBytes
end Norito.Release.StartBits
