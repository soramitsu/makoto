import CrcAffine
import CrcScalarBytes
namespace CrcEdgeRegs
open CrcScalarBytes CrcAffine
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
def size (p : Phase) (r : Nat) := if p = .long ∧ r < 8 then 16 else r
def observed : Phase → Nat → Forms
@0@  | _,_ => default
theorem registersMatch (p : Phase) (r : Fin 16) : observed p r = packet (p = .tail) (p ≠ .long) (size p r) := by
  cases p <;> revert r <;> decide +kernel
def register (p : Phase) (r : Nat) (seed : BitVec 64) (xs : List Byte) :=
  (observed p r).eval (xs.reverse.map (·.setWidth 64) ++ (if p = .tail then [seed] else []))
theorem result (p : Phase) (r : Fin 16) (seed : BitVec 64) (xs : List Byte) (len : xs.length = size p r) :
    register p r seed xs = let v := xs.foldl Makoto.Crc64Fold.byteUpdate (if p = .tail then seed else ~~~0)
                           if p = .long then v else ~~~v := by
  unfold register; rw [registersMatch,← len]
  have law := correct (decide (p = .tail)) (decide (p ≠ .long)) seed xs
  cases p <;> simpa using law
#print axioms registersMatch
#print axioms result
end CrcEdgeRegs
