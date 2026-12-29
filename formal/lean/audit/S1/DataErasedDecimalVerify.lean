import DataErasedDecimalEntry

/-! Verify digit counting for every unsigned input in the published
    domain. The question checker proves its six lemma laws locally.
    The running program gets no extra hypotheses or machine steps. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Decimal
open Schema Interleaved.Table.Shapes
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

attribute [local instance] decimal

def verify (bs : List UInt8) (i fuel : Nat) : Option (Program × Func × Block) := do
  let (p,f,code,gs) ← Erased.prepare bs i fuel
  guard (checks p && matchesEntry p f && gs.all accepts)
  return (p,f,code)

def ReturnsWidth (bs : List UInt8) (p : Program) (f : Func)
    (i : Nat) (x : Int) (b : Budget) (n : Nat) : Prop :=
  ∃ out, entryAt (bs.length+1) bs i (args x) b n = .success out ∧
    out.value = number (width x) .Usize ∧ Promises p f (args x) out.memory out.value ∧
    Ensures p i (args x) b n out

theorem verified {bs : List UInt8} {i fuel : Nat} {p : Program} {f : Func} {code : Block}
    (ok : verify bs i fuel = some (p,f,code)) (x : Int) (domain : 0 ≤ x ∧ x ≤ limit) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧ f.body = some code ∧
    Equation p ∧ 1 ≤ width x ∧ width x ≤ 37 ∧
    (∀ b n, ReturnsWidth bs p f i x b n ∨
      ∃ site tick, entryAt (bs.length+1) bs i (args x) b n = .rejected .limit site tick) ∧
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n,
      rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < n →
      ReturnsWidth bs p f i x b n := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
  obtain ⟨⟨p,f,code,gs⟩,made,_,⟨⟨eqs,shape⟩,rows⟩,rfl,rfl,rfl⟩ := ok
  simp only [matchesEntry,Bool.and_eq_true,decide_eq_true_eq] at shape
  obtain ⟨⟨⟨⟨⟨⟨one,ret,finite,stable⟩,flat⟩,decl⟩,_⟩,req⟩,prom⟩ := shape
  obtain ⟨d,at',typeOf⟩ := (Option.any_eq_true ..).mp decl
  have range : Data.inRange .U128 x = true := by
    simp [Data.inRange,Data.signed,Data.bits]
    unfold limit at domain
    omega
  have good : Static.Admissible p f (args x) :=
    Interleaved.Table.integerOK one at' (of_decide_eq_true typeOf) range
  have supp := pre req flat domain.2
  have info := prepared made
  have answered : ∀ g ∈ gs, g.Valid p := fun g mem => valid (List.all_eq_true.mp rows g mem)
  refine ⟨Raw.uniqueAt info.read,info.index,info.body,equation eqs,positive x,boundedWidth domain.2,?_,?_⟩
  · intro b n
    rcases safeEntry (b := b) (n := n) made (fun g mem _ => answered g mem) good supp with
      ⟨out,done,post,safe⟩|lim
    · exact .inl ⟨out,done,result info.index ret stable prom post safe,post,safe⟩
    · exact .inr lim
  · obtain ⟨steps,halts⟩ := totalEntry made answered finite good supp
    refine ⟨steps,fun b depth enough n rank' => ?_⟩
    obtain ⟨out,done,post,safe⟩ := halts b depth enough n rank'
    exact ⟨out,done,result info.index ret stable prom post safe,post,safe⟩

#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Decimal
