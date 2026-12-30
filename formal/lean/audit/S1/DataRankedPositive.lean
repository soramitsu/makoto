import DataRankedPaddedModel

/-! Monotonicity for a simultaneous group of Boolean equations.
    Tests, let initializers and call arguments are evaluated in the
    unchanged environment. A call to the group can occur as a
    proposition, in either branch, a conjunction or a disjunction. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Positive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def accepts (prior group : Nat → Bool) : Spec → Bool
  | ⟨.Call i args,.Bool,_⟩ => (prior i || group i) && saysAll prior args
  | ⟨.If c a b,_,_⟩ => says prior c && accepts prior group a && accepts prior group b
  | ⟨.Let _ a b,_,_⟩ => says prior a && accepts prior group b
  | ⟨.Binary .And a b,_,_⟩ | ⟨.Binary .Or a b,_,_⟩ =>
    accepts prior group a && accepts prior group b
  | e => says prior e

def Incl (group : Nat → Bool) (M N : Meaning) : Prop :=
  ∀ i, group i = true → ∀ xs, @Meaning.truth M i xs → @Meaning.truth N i xs

variable {p : Program} {M N : Meaning} {prior group : Nat → Bool}

theorem mono (same : Same M N prior) (le : Incl group M N)
    (e : Spec) (v : View) (ok : accepts prior group e = true) :
    (@mean M p v e).yes → (@mean N p v e).yes := by
  fun_induction accepts prior group e generalizing v
  case case1 i args _ =>
    have prop : isBool p .Bool = true := rfl
    obtain ⟨call,read⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,prop,if_true,judgedYes,same.means args v read]
    rcases Bool.or_eq_true_iff.mp call with old | current
    · rw [(same i old).2]
      exact id
    · exact le i current _
  case case2 c a b _ _ ih jh =>
    obtain ⟨pair,no⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨cond,yes⟩ := Bool.and_eq_true_iff.mp pair
    simp only [mean,same.mean c v cond]
    unfold either
    split
    · exact ih _ yes
    · exact jh _ no
  case case3 k a b _ _ ih =>
    obtain ⟨value,body⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,same.mean a v value]
    exact ih _ body
  case case4 a b _ _ ih jh =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,meanBinary,judgedYes]
    exact fun h => ⟨ih _ left h.1,jh _ right h.2⟩
  case case5 a b _ _ ih jh =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,meanBinary,judgedYes]
    exact Or.imp (ih _ left) (jh _ right)
  case case6 =>
    rw [same.mean _ _ ok]
    exact id

theorem equal (same : Same M N prior)
    (agree : ∀ i, group i = true → @Meaning.truth M i = @Meaning.truth N i)
    (e : Spec) (v : View) (ok : accepts prior group e = true) :
    @mean M p v e = @mean N p v e := by
  fun_induction accepts prior group e generalizing v
  case case1 i args _ =>
    have prop : isBool p .Bool = true := rfl
    obtain ⟨call,read⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,prop,if_true,same.means args v read]
    rcases Bool.or_eq_true_iff.mp call with old | current
    · rw [(same i old).2]
    · rw [agree _ current]
  case case2 c a b _ _ ih jh =>
    simp only [Bool.and_eq_true] at ok
    simp only [mean,same.mean c v ok.1.1,ih _ ok.1.2,jh _ ok.2]
  case case3 k a b _ _ ih =>
    obtain ⟨value,body⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,same.mean a v value,ih _ body]
  case case4 a b _ _ ih jh | case5 a b _ _ ih jh =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    simp only [mean,ih _ left,jh _ right]
  case case6 => exact same.mean _ _ ok

#print axioms mono
#print axioms equal
end Makoto.S1.Raw.Full.Goal.Ranked.Positive
