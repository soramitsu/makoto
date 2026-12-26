/-! Normal forms for the guarded additions and final clamp in the
    released echo counter. Each join uses only its taken predecessor. -/
namespace Makoto.S1.StatsProof
set_option autoImplicit false

theorem satJoin {x delta operand bound taken sum fallback joined out : Int} {b : Bool}
    (read : operand = x) (room : bound = 18446744073709551615 - delta)
    (guarded : b = decide (operand ≤ bound))
    (read' : b = true → taken = x)
    (add : b = true → sum = taken + delta)
    (full : b = false → fallback = 18446744073709551615)
    (yes : b = true → joined = sum) (no : b = false → joined = fallback)
    (result : out = joined) :
    out = if x + delta ≤ 18446744073709551615 then x + delta else 18446744073709551615 := by
  split
  · have h : b = true := guarded.trans (decide_eq_true (by omega))
    rw [result, yes h, add h, read' h]
  · have h : b = false := guarded.trans (decide_eq_false (by omega))
    rw [result, no h, full h]

theorem capJoin {x bound left right joined out : Int} {b : Bool}
    (guarded : b = decide (x ≤ bound))
    (ok : b = true → left = x) (clamp : b = false → right = bound)
    (yes : b = true → joined = left) (no : b = false → joined = right)
    (result : out = joined) :
    out = if x ≤ bound then x else bound := by
  split
  · have h : b = true := guarded.trans (decide_eq_true (by omega))
    rw [result, yes h, ok h]
  · have h : b = false := guarded.trans (decide_eq_false (by omega))
    rw [result, no h, clamp h]

theorem capSat {x bound : Int} (word : bound ≤ 18446744073709551615) :
    (if (if x ≤ 18446744073709551615 then x else 18446744073709551615) ≤ bound then
       (if x ≤ 18446744073709551615 then x else 18446744073709551615)
     else bound) = (if x ≤ bound then x else bound) := by
  by_cases h : x ≤ 18446744073709551615
  · simp [h]
  · rw [if_neg h, if_neg (show ¬ x ≤ bound by omega)]
    split <;> omega

end Makoto.S1.StatsProof
