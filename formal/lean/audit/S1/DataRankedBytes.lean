import DataRankedIndependent

/-! Avoid repeatedly shifting a whole library-sized integer by one
    byte. Group the input in halves. The reader still checks every
    byte and the result is independent of the number of splits. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Bytes
open Windows Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def combine (a b : CoreBytes.Bytes) : CoreBytes.Bytes :=
  (a.1+b.1,a.2+(b.2 <<< (8*a.1)))

theorem append (a b : List UInt8) : little (a ++ b) = little a + 256 ^ a.length * little b := by
  induction a with
  | nil => simp [little]
  | cons x xs ih =>
    simp only [List.cons_append,little,List.length_cons,ih,Nat.mul_add,Nat.pow_succ,
      Nat.add_assoc,Nat.mul_assoc]
    rw [Nat.mul_left_comm]

theorem join (a b : List UInt8) : combine (pack a) (pack b) = pack (a ++ b) := by
  simp only [pack,combine,List.length_append,append,Nat.shiftLeft_eq,Nat.pow_mul]
  rw [Nat.mul_comm (little b)]

def pieces : Nat → List UInt8 → CoreBytes.Bytes
  | 0,bs => packQuick bs
  | k+1,bs =>
    if bs.length ≤ 128 then packQuick bs
    else
      let middle := bs.length / 2
      combine (pieces k (bs.take middle)) (pieces k (bs.drop middle))

theorem packed (depth : Nat) (bs : List UInt8) : pieces depth bs = pack bs := by
  induction depth generalizing bs with
  | zero => exact packQuickEq bs
  | succ k ih =>
    rw [pieces]
    split
    · exact packQuickEq bs
    · simp only [ih,join,List.take_append_drop]

def read (depth fuel : Nat) (bs : List UInt8) : Option Program := do
  let tree ← jsonAt fuel bs
  guard (CoreBytes.encode fuel tree = some (pieces depth bs))
  Schema.decode tree

theorem readEq (depth fuel : Nat) (bs : List UInt8) : read depth fuel bs = decodeAt fuel bs := by
  simp only [read,packed,decodeAt]

theorem unique {depth fuel : Nat} {bs : List UInt8} {p : Program}
    (ok : read depth fuel bs = some p) : ∀ q, Represents bs q ↔ q = p := by
  rw [readEq] at ok
  exact uniqueAt ok

#print axioms append
#print axioms join
#print axioms packed
#print axioms readEq
#print axioms unique
end Makoto.S1.Raw.Full.Goal.Ranked.Bytes
