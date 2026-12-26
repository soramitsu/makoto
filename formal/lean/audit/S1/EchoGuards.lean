import Makoto.V2

namespace Makoto.S1.EchoReleased
set_option autoImplicit false

theorem prefixLength (xs : List Int) (k : Int) (lo : 0 ≤ k) (hi : k ≤ Seq.len xs) :
    Seq.len (V2.list_slice xs 0 k) = k := by
  simp [Seq.len, V2.list_slice] at *
  omega

theorem digitWindow {n : Int} {a b c d e : Bool}
    (test : a = decide (n < 1)) (yes : a = true → b = true)
    (test' : a = false → d = decide (n > 5))
    (no : a = false → c = d) (join : a = true → e = b)
    (join' : a = false → e = c) (result : e = false) :
    1 ≤ n ∧ n ≤ 5 := by
  have pass : a = false := by
    cases h : a
    · rfl
    · have bad := (join h).trans (yes h)
      rw [result] at bad
      contradiction
  have low := of_decide_eq_false (test.symm.trans pass)
  have high := of_decide_eq_false ((test' pass).symm.trans
    ((no pass).symm.trans ((join' pass).symm.trans result)))
  omega

end Makoto.S1.EchoReleased
