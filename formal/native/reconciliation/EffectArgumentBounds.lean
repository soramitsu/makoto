import EffectArgumentIndex

/-! From an actual execution site, including its guard and local
program index, to the interval of the argument consumed by the call. -/
namespace NiuePay.EffectArgumentBounds
open EffectArguments ArgumentRows OperandMachine OperandSites
open InnerPaths InnerChain InnerHandlers InnerRealized
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

theorem bounded (q : Claim) (mem : q ∈ claims) (s : Site)
    (idx : OrderedSites.rows[q.site]? = some (s.gated,s.index.val))
    (r : Registers) (ok : atCall s r) (c : Bool) (args : List Scalar.Arg)
    (hit : evaluate s r ok c = some (.invoke args)) :
    ∃ n : Int, args[q.position]? = some (.number n) ∧ lower q.param ≤ n ∧ n ≤ upper q.param := by
  obtain ⟨_,atIndex⟩ := EffectArgumentIndex.located q mem
  have prog : s.index.val = q.program := congrArg Prod.snd (Option.some.inj (idx.symm.trans atIndex))
  obtain ⟨p,assigned,atField⟩ := EffectArgumentIndex.formula q mem
  have pos : OperandCorpus.programs[s.index.val]? = some s.program :=
    List.getElem?_eq_getElem (by rw [OperandCorpus.size]; exact s.index.isLt)
  rw [prog] at pos
  have eq : s.program = p := Option.some.inj (pos.symm.trans assigned)
  exact argument s r ok c args hit q.param q.position q.proof.f (by rw [eq]; exact atField)
    q.proof.good

variable {α : Type}

theorem reached (a : Environment α) (j : Fin 3909)
    (s t : Store (World α)) (i : Nat)
    (hit : InnerEntry.run a j s true = (t,.out (.call i))) (entry : InnerEntry.fetch a j) :
    ∃ (lt : i < (decoder j).count),
      let p := InnerJoin.lookup (decoder j) ⟨i,lt⟩
      ∃ (ok : atCall p a.regs) (args : List Scalar.Arg),
        (∀ c, evaluate p a.regs ok c = some (.invoke args)) ∧
        ∀ q ∈ claims, q.site = (decoder j).offset+i →
          ∃ n : Int, args[q.position]? = some (.number n) ∧
            lower q.param ≤ n ∧ n ≤ upper q.param := by
  obtain ⟨_,lt,_,ok,args,_,invoke⟩ := InnerInvocation.arguments a j s t i hit entry
  refine ⟨lt,ok,args,invoke,?_⟩
  intro q mem same
  apply bounded q mem _ _ _ ok false args (invoke false)
  rw [same]
  exact List.getElem?_eq_getElem (InnerJoin.position (decoder j) ⟨i,lt⟩).isLt

#print axioms bounded
#print axioms reached
end
end NiuePay.EffectArgumentBounds
