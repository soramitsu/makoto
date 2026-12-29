import DataRankedAbsorbRead

/-! Value and proposition calls have different projections. Use
    agreement between those projections only at the current function,
    where it follows from the defining equation. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Absorb
open Schema
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Coherent (M : Meaning) (i : Nat) : Prop :=
  ∀ xs, @Meaning.truth M i xs ↔ (@Meaning.value M i xs).yes

variable {p : Program} {M N : Meaning} {i : Nat} {f : SpecFn} {c : Code}

theorem coherent (all : Follows p M) (hit : p.specFns[i]? = some f) : Coherent M i := by
  intro xs
  obtain ⟨val,truth⟩ := all _ _ xs hit
  rw [val]
  exact truth

private theorem shape (code : form i f.body = some c) (ok : safe f c = true)
    (same : Coherent M i) (xs : Args) :
    @mean M p (.given f xs) f.body = body (rule p f c ok) (@Meaning.value M i) xs := by
  unfold Coherent at same
  have valid := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨fields,args⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨zero,head⟩ := Bool.and_eq_true_iff.mp fields
  have values := Same.means (M := M) (N := FiniteChain.empty) (p := p)
    (S := fun _ => false) (by intro _ bad; contradiction) c.args (.given f xs) args
  have yes : isBool p .Bool = true := rfl
  generalize f.body = raw at code ⊢
  unfold form at code
  split at code <;> try contradiction
  all_goals
    split at code <;> try contradiction
    rename_i equal
    rw [beq_iff_eq] at equal
    subst i
    cases code
    simp only [mean,meanBinary,FiniteChain.math,yes,FiniteChain.zero,Option.getD_some,
      Bool.false_eq_true,if_false,if_true,judgedYes,values,FiniteChain.stable zero M p,
      FiniteChain.stable head M p,same]
    simp only [either,body,rule,Mode.apply]
    split <;> rfl

theorem equation (ok : read i f = some c) (same : Coherent M i) (xs : Args) :
    @mean M p (.given f xs) f.body =
      body (rule p f c (parsed ok)) (@Meaning.value M i) xs :=
  shape (Option.filter_eq_some_iff.mp ok).1 (parsed ok) same xs

theorem agree (hit : p.specFns[i]? = some f) (ok : read i f = some c)
    (left : Follows p M) (right : Follows p N) (xs : Args) (n : Nat)
    (index : (View.given f xs).cur c.key = .int n) :
    @Meaning.value M i xs = @Meaning.value N i xs ∧
    @Meaning.truth M i xs = @Meaning.truth N i xs := by
  have one := fun (T : Meaning) (all : Follows p T) =>
    forced (rule p f c (parsed ok)) (x := @Meaning.value T i)
      (fun ys => (all _ _ ys hit).1.trans (equation ok (coherent all hit) ys)) xs n index
  have eq := (one M left).trans (one N right).symm
  exact ⟨eq,by rw [propext (coherent left hit xs),propext (coherent right hit xs),eq]⟩

#print axioms coherent
#print axioms equation
#print axioms agree
end Makoto.S1.Raw.Full.Goal.Ranked.Absorb
