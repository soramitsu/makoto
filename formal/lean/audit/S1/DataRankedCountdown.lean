import DataRankedBooleanPrefix

/-! An exact equality test may fail even when the numeric distance
    vanishes on malformed inputs. Use the actual test. The common
    fixed answer is needed only after crossing the endpoint. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Countdown
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Rule where
  index : Args → Image
  limit : Args → Image
  next : Args → Args
  initial : Args → Image
  apply : Args → Image → Image
  fixed : Image
  get : ∀ xs, index (next xs) = .int ((index xs).num-1)
  stop : ∀ xs, limit (next xs) = limit xs
  stays : ∀ xs, apply xs fixed = fixed

namespace Rule
variable (r : Rule)

def gap (xs : Args) : Int := (r.index xs).num - (r.limit xs).num

theorem less (xs : Args) : r.gap (r.next xs) = r.gap xs - 1 := by
  rw [gap,gap,r.get,r.stop,Image.numInt]
  omega

noncomputable def body (x : Args → Image) (xs : Args) :=
  either (r.index xs = r.limit xs) (r.initial xs) (r.apply xs (x (r.next xs)))

open Classical in
noncomputable def result (xs : Args) : Image :=
  if r.index xs = r.limit xs then r.initial xs
  else if _pos : 0 < r.gap xs then r.apply xs (result (r.next xs))
  else r.fixed
termination_by (r.gap xs).toNat
decreasing_by rw [r.less]; omega

theorem below (xs : Args) (neg : r.gap xs < 0) : r.result xs = r.fixed := by
  have nz : r.index xs ≠ r.limit xs := by
    intro eq
    simp [gap,eq] at neg
  rw [result,if_neg nz,dif_neg (by omega)]

theorem solves (xs : Args) : r.result xs = r.body r.result xs := by
  rw [body,either,result]
  split
  · rfl
  split
  · rfl
  rw [r.below (r.next xs) (by rw [r.less]; omega),r.stays]

theorem forced {x : Args → Image} (ok : ∀ xs, x xs = r.body x xs) (xs : Args)
    (a : Int) (n : Nat) (finish : r.limit xs = .int a) (start : r.index xs = .int (a+n)) :
    x xs = r.result xs := by
  induction n generalizing xs with
  | zero =>
    have same : r.index xs = r.limit xs := by rw [start,finish]; simp
    rw [ok xs,body,either,result,if_pos same,if_pos same]
  | succ n ih =>
    have pos : 0 < r.gap xs := by rw [gap,start,finish,Image.numInt,Image.numInt]; omega
    have diff : r.index xs ≠ r.limit xs := by intro eq; simp [gap,eq] at pos
    have next : r.index (r.next xs) = .int (a+n) := by
      rw [r.get,start,Image.numInt]
      congr 1
      omega
    rw [ok xs,body,either,result,if_neg diff,if_neg diff,dif_pos pos,
      ih _ ((r.stop xs).trans finish) next]

#print axioms less
#print axioms solves
#print axioms forced
end Rule
end Makoto.S1.Raw.Full.Goal.Ranked.Countdown
