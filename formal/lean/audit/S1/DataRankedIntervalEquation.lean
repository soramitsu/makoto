import DataRankedInterval

/-! The recursive call uses the original arguments, and the
    surrounding helper is evaluated on the recursive value and
    the original second argument expression. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Interval
open Schema
open FiniteChain (Args Link)
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {p : Program} {f : SpecFn} {i : Nat} {c : Code} {M : Meaning}

theorem given4 (fp : f.params = [0,1,2,3]) (xs : Args) :
    (View.given f xs).cur 0 = arg xs 0 ∧ (View.given f xs).cur 1 = arg xs 1 ∧
    (View.given f xs).cur 2 = arg xs 2 ∧ (View.given f xs).cur 3 = arg xs 3 := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => simp [View.given,fp,arg,List.lookup_cons]

private theorem shape (code : form i f.body = some c) (ok : safe p f c = true)
    (prior : Same M (Helpers.model p) (Helpers.known p)) (xs : Args) :
    @mean M p (.given f xs) f.body =
      (link p f c ok).body (@Meaning.value M i) xs := by
  have pass := ok
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨params,base⟩,data⟩,helper⟩ := pass
  have result := (prior c.helper (by simp [Helpers.known,helper])).1
  have word : isBool p (.Int .U64) = false := rfl
  generalize f.body = raw at code ⊢
  unfold form at code
  split at code <;> try contradiction
  all_goals
    split at code <;> try contradiction
    rename_i equal
    rw [beq_iff_eq] at equal
    subst i
    cases code
  · obtain ⟨x,y,z⟩ := FiniteChain.given3 params xs
    simp only [mean,means,meanBinary,FiniteChain.math,FiniteChain.one,word,Option.getD_some,
      Bool.false_eq_true,if_false,judgedYes,x,y,z,result,
      FiniteChain.stable base M p,FiniteChain.stable data M p]
    simp only [Link.body,link,combine,Code.key,Code.put,either,if_false,Bool.false_eq_true]
    split <;> rename_i branch <;> simp [branch] <;> rfl
  · obtain ⟨x,y,z,w⟩ := given4 params xs
    simp only [mean,means,meanBinary,FiniteChain.math,FiniteChain.one,word,Option.getD_some,
      Bool.false_eq_true,if_false,judgedYes,x,y,z,w,result,
      FiniteChain.stable base M p,FiniteChain.stable data M p]
    simp only [Link.body,link,combine,Code.key,Code.put,either,if_true]
    split <;> rename_i branch <;> simp [branch] <;> rfl

theorem equation (ok : read p i f = some c)
    (prior : Same M (Helpers.model p) (Helpers.known p)) (xs : Args) :
    @mean M p (.given f xs) f.body =
      (link p f c (parsed ok)).body (@Meaning.value M i) xs :=
  shape (Option.filter_eq_some_iff.mp ok).1 (parsed ok) prior xs

#print axioms given4
#print axioms equation
end Makoto.S1.Raw.Full.Goal.Ranked.Interval
