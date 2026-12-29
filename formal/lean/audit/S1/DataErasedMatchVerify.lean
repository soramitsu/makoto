import DataErasedMatchEntry

/-! Removing the validity premise for the unsigned scalar cases.
    Every row including each lemma conclusion must pass the same
    proof-producing decision rule used by the prefix checker. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

def verify (bs : List UInt8) (i fuel : Nat) : Option (Program × Func × Block) := do
  let (p,f,all,gs) ← prepare bs i fuel
  guard (gs.all scalar)
  guard (f.params.length = 1 ∧ f.ret = .Bool ∧ f.requires = [] ∧ f.mayDiverge = false)
  guard (f.locals.all fun d => Goal.stored d.ty)
  let d ← f.locals[0]?
  guard (d.ty = .Int .U32)
  guard (f.ensures.any demandsYes)
  return (p,f,all)

variable [Meaning] {p : Program} {f : Func} {args : List Value}
    {gs : List Obligation} {i n fuel : Nat} {bs : List UInt8}
    {all : Block} {b : Budget} {out : Full.Good}

theorem verified (ok : verify bs i fuel = some (p,f,all)) (x : UInt32) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[i]? = some f ∧ f.body = some all ∧
    (∀ b n, AnswersTrue bs p f i (argument x) b n ∨
      ∃ site tick, entryAt (bs.length+1) bs i (argument x) b n = .rejected .limit site tick) ∧
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n,
      rank b (⟨Raw.start machine i all,[],0⟩ : Config Window) < n →
      AnswersTrue bs p f i (argument x) b n := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,all,gs⟩,made,_,valid,_,⟨one,ret,noReq,finite⟩,_,flat,_,decl,_,ty,_,yes,
    rfl,rfl,rfl⟩ := ok
  have info := prepared made
  have good := inputOK (p := p) one decl ty x
  change f.requires = [] at noReq
  have pre : Requires p f (argument x) :=
    ⟨Within.flat flat,fun c mem => by simp [noReq] at mem⟩
  have allGood : ∀ g ∈ gs, g.Valid p := fun g mem => proved (List.all_eq_true.mp valid g mem)
  refine ⟨Raw.uniqueAt info.read,info.index,info.body,?_,?_⟩
  · intro b n
    rcases safeEntry (b := b) (n := n) made (fun g mem _ => allGood g mem) good pre with
      ⟨out,done,post,sound⟩|limit
    · exact .inl ⟨out,done,returnsTrue info.index ret yes post sound,post,sound⟩
    · exact .inr limit
  · obtain ⟨steps,halts⟩ := totalEntry made allGood finite good pre
    refine ⟨steps,fun b depth enough n rank => ?_⟩
    obtain ⟨out,done,post,sound⟩ := halts b depth enough n rank
    exact ⟨out,done,returnsTrue info.index ret yes post sound,post,sound⟩

#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved
