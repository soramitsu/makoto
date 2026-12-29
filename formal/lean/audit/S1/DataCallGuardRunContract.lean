import DataCallGuardRunExact

/-! The exact in-bounds permutations and both failure locations.
    The distinct case spends six ticks, while equal indices skip the
    intrinsic. Both consume one more driver turn than ticks. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
open Schema Goal
open Generic (array octet byteOk inputSize)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

variable {xs : List UInt8} {i j : Nat} {b : Budget} {n : Nat}

theorem observed (h : Small xs i j) {r : Report} (atRow : expected b n h = r) :
    Agrees (execution b n xs i j) b n xs i j r :=
  Eq.mp (congrArg (Agrees (execution b n xs i j) b n xs i j) atRow) (result h b n).2

theorem distinct (h : Small xs i j) (left : i < xs.length) (right : j < xs.length) (apart : i ≠ j)
    (room : 0 < b.depth) (steps : 6 ≤ b.steps) (fuel : 7 ≤ n) :
    ∃ ys : List UInt8, Returned (execution b n xs i j) b n xs i j 6 unit (some (array ys)) ∧
      ys.length = xs.length ∧ ys[i]? = xs[j]? ∧ ys[j]? = xs[i]? ∧
      ∀ k, k ≠ i → k ≠ j → ys[k]? = xs[k]? := by
  have ok : Generic.Input xs i j := ⟨h.len,left,right,apart⟩
  have row : expected b n h = answer (Generic.swapped ok) 6 := by
    simp (disch := omega) only [expected,atFirst,atSecond,armResult,endOf,pay,pop,
      dif_pos left,dif_pos right,dif_pos apart,if_neg]
  exact ⟨Generic.swapped ok,observed h row,by simp [Generic.swapped],Generic.positions ok⟩

theorem equal (h : Small xs i i) (left : i < xs.length)
    (room : 0 < b.depth) (steps : 5 ≤ b.steps) (fuel : 6 ≤ n) :
    Returned (execution b n xs i i) b n xs i i 5 unit (some (array xs)) := by
  have row : expected b n h = answer xs 5 := by
    simp (disch := omega) only [expected,atFirst,atSecond,armResult,endOf,pay,pop,
      dif_pos left,dif_neg (show ¬ i ≠ i by simp),if_neg]
  exact observed h row

theorem firstBounds (h : Small xs i j) (left : xs.length ≤ i)
    (room : 0 < b.depth) (steps : 1 ≤ b.steps) (fuel : 1 ≤ n) :
    execution b n xs i j = .rejected .bounds 0 1 := by
  have row : expected b n h = .refused .bounds 0 1 := by
    simp only [expected,atFirst,pay,dif_neg (Nat.not_lt_of_ge left)]
    repeat' first | rfl | omega | split
  exact observed h row

theorem secondBounds (h : Small xs i j) (left : i < xs.length) (right : xs.length ≤ j)
    (room : 0 < b.depth) (steps : 2 ≤ b.steps) (fuel : 2 ≤ n) :
    execution b n xs i j = .rejected .bounds 1 2 := by
  have row : expected b n h = .refused .bounds 1 2 := by
    simp only [expected,atFirst,atSecond,pay,dif_pos left,dif_neg (Nat.not_lt_of_ge right)]
    repeat' first | rfl | omega | split
  exact observed h row

#print axioms distinct
#print axioms equal
#print axioms firstBounds
#print axioms secondBounds
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
