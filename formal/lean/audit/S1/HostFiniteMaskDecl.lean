import HostFiniteMask
import DataSpecQuestions
import DataLemmaQuestions

/-! Check the specification, lemma and example questions separately
    from the laws instantiated in executable bodies. -/
namespace Makoto.S1.HostReserve.VC.Package.Mask
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {g : Obligation} {t : Term} {bytes : List UInt8}

def folded (x y : Term) := word (word x y) y

def declaration (p : Schema.Program) (g : Obligation) : Bool :=
  match g.claim with
  | .bin .and (.bin .le _ (.word .bxor 32 false x y)) _ =>
    decide (g.claim = (word x y).range .U32)
  | .bin .eq (.word .bxor 32 false _ y) x =>
    g.binders.any fun a => decide (a.ty = .Int .U32 ∧ x = .var a.name ∧
      x.range .U32 ∈ g.hyps ∧ g.claim = (folded x y).eq x)
  | .bin .eq (.app i (.cons _ (.cons y .nil))) x =>
    Law.lookup p i [0,1] Law.toggles && decide
      (g.claim = (call i (call i x y) y).eq x ∧ (folded x y).eq x ∈ g.hyps)
  | _ => false

theorem declarationValid [m : Meaning] (eqs : Follows p m) (ok : declaration p g = true) :
    g.Valid p := by
  intro ρ fit facts
  unfold declaration at ok
  split at ok <;> try contradiction
  · have eq := of_decide_eq_true ok
    rw [eq]
    apply rangeHolds.mpr
    apply (rangeEq _ _).mpr
    simp only [word,Term.valWord,Image.numInt,bitwise,Data.signed,Data.bits]
    exact valueFits _
  · rename_i y x _
    simp only [List.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨a,mem,ty,rfl,range,claim⟩ := ok
    have hx := fit a mem
    rw [ty] at hx
    have limit := (rangeEq _ _).mp (rangeHolds.mp (facts _ range))
    rw [claim,Term.holdsEq]
    simp only [folded,word,Term.valWord,Term.valVar,Image.numInt,bitwise] at limit ⊢
    generalize val : ρ a.name = d at hx limit ⊢
    cases hx with
    | @int _ n _ =>
      simp only [Image.numInt,Data.signed,Data.bits] at limit ⊢
      rw [reread,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,Full.stored limit]
  · rename_i i y x _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨lookup,claim,prior⟩ := ok
    rw [claim,Term.holdsEq,same eqs lookup]
    have given := Term.holdsEq.mp (facts _ prior)
    simp only [word,folded,Term.valWord,same eqs lookup] at given ⊢
    exact given

open ExampleGoals

def reduced (p : Schema.Program) : Term → Term
  | .bin .eq a (.app i (.cons x (.cons y .nil))) =>
    if Law.lookup p i [0,1] Law.toggles then a.eq (word x y) else a.eq (call i x y)
  | .not a => .not (reduced p a)
  | a => a

theorem reduceHolds [m : Meaning] (eqs : Follows p m) (ρ : Valuation) (a : Term) :
    (reduced p a).holds p ρ ↔ a.holds p ρ := by
  induction a using reduced.induct p with
  | case1 a i x y ok =>
    rw [reduced,if_pos ok]
    change (a.eq (word x y)).holds p ρ ↔ (a.eq (call i x y)).holds p ρ
    rw [Term.holdsEq,Term.holdsEq,same eqs ok]
  | case2 a i x y no =>
    rw [reduced,if_neg no]
    rfl
  | case3 a ih => simp only [reduced,Term.holdsNot,ih]
  | case4 => unfold reduced; split <;> first | rfl | contradiction | grind

def examples (p : Schema.Program) : Bool :=
  p.examples.all fun e => (questions p e).any fun qs =>
    qs.all fun t => (Scalar.evaluate (reduced p t)).any Scalar.Answer.truth

theorem examplesValid [m : Meaning] (eqs : Follows p m) (ok : examples p = true) :
    Scalar.Verified p := by
  intro e he
  have checked := List.all_eq_true.mp ok e he
  unfold questions at checked
  cases made : plan p e with
  | none => simp [made] at checked
  | some q =>
    simp only [made,Option.map_some,Option.any_some] at checked
    refine ⟨q,rfl,fun ρ => ?_⟩
    rw [← Scalar.sign made,← ExampleGoals.meaning]
    intro t mem
    have checkedT := List.all_eq_true.mp checked t mem
    rw [Option.any_eq_true] at checkedT
    obtain ⟨v,found,yes⟩ := checkedT
    exact (reduceHolds eqs ρ t).mp ((Scalar.agrees (p := p) (ρ := ρ) found).2.mpr yes)

def declarations (p : Schema.Program) : Bool :=
  ((List.range p.specFns.length).all fun i =>
    (SpecQuestions.goals p i).any fun qs => qs.all fun q => declaration p q.obligation) &&
  ((List.range p.lemmas.length).all fun i =>
    (LemmaQuestions.goals p i).any fun qs => qs.all (declaration p)) &&
  examples p

def Declarations [Meaning] (p : Schema.Program) : Prop :=
  (∀ i, i < p.specFns.length → ∃ qs, SpecQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.obligation.Valid p) ∧
  (∀ i, i < p.lemmas.length → ∃ qs, LemmaQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.Valid p) ∧
  Scalar.Verified p

theorem proved [m : Meaning] (eqs : Follows p m) (ok : declarations p = true) : Declarations p := by
  obtain ⟨both,ex⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨specs,lemmas⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨?_,?_,examplesValid eqs ex⟩
  · intro i lt
    have answer := List.all_eq_true.mp specs i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => declarationValid eqs (List.all_eq_true.mp answers q mem)⟩
  · intro i lt
    have answer := List.all_eq_true.mp lemmas i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => declarationValid eqs (List.all_eq_true.mp answers q mem)⟩

def complete (bytes : List UInt8) : Option Schema.Program := do
  let p ← verify bytes
  guard (declarations p)
  return p

theorem certified (ok : complete bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → @Declarations m p ∧
      ∀ next, @AllGoals m p next ∧ @Correct m p next := by
  simp only [complete,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,accepted,rfl⟩ := ok
  obtain ⟨unique,model,core⟩ := fromBytes read
  exact ⟨unique,model,fun _ eqs => ⟨proved eqs accepted,core _ eqs⟩⟩

#print axioms certified
end Makoto.S1.HostReserve.VC.Package.Mask
