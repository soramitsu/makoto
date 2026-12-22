import InnerEntry
import InnerCoverageRows

/-! From the generated decoder reaching a call to its source label,
the definedness of every consumed argument, and its complete vector. -/
namespace NiuePay.InnerInvocation
open InnerPaths InnerChain InnerJoin InnerEntry InnerHandlers InnerRealized
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

variable {α : Type}

theorem defined (a : Environment α) (j : Fin 3909) (s t : Store (World α))
    (i : Fin (decoder j).count) (hit : Passed a j s t i.val) (entry : fetch a j) :
    OperandSites.atCall (lookup (decoder j) i) a.regs := by
  rcases InnerCoverage.every j i with plain |
      ⟨x,mem,id,_,site,code⟩ | ⟨b,x,found,mem,id,_,flag,code⟩ | ⟨b,x,found,mem,id,_,flag,code⟩
  · exact InnerPlain.at_site _ _ plain
  · exact guarded a j s t i hit entry x mem id site code
  · exact builtin a j s t i hit entry b x found mem id flag code
  · exact reply a j s t i hit entry b x found mem id flag code

theorem arguments (a : Environment α) (j : Fin 3909) (s t : Store (World α))
    (i : Nat) (hit : run a j s true = (t,.out (.call i))) (entry : fetch a j) :
    run a j s false = (t,.out (.call i)) ∧
    ∃ (bound : i < (decoder j).count),
      (labels InnerJoin.inventory)[(decoder j).offset+i]? = some (tag (decoder j) i) ∧
      ∃ (ok : OperandSites.atCall (lookup (decoder j) ⟨i,bound⟩) a.regs), ∃ vs,
        vs.length = (lookup (decoder j) ⟨i,bound⟩).program.2.length ∧
        ∀ c, OperandSites.evaluate (lookup (decoder j) ⟨i,bound⟩) a.regs ok c = some (.invoke vs) := by
  have here := selected_path a j s t i hit
  have bound := in_range _ _ _ i here.2
  have ok := defined a j s t ⟨i,bound⟩ here entry
  have member : decoder j ∈ InnerJoin.inventory := List.get_mem _ _
  have result := invoke _ member _ _ ⟨i,bound⟩ here.2 ok
  exact ⟨(same _ _ _).symm.trans hit,bound,result.1,ok,result.2.2⟩

theorem reverse (a : Environment α) (j : Fin 3909) (s t : Store (World α))
    (i : Nat) (hit : run a j s false = (t,.out (.call i))) (entry : fetch a j) :
    ∃ (bound : i < (decoder j).count)
      (ok : OperandSites.atCall (lookup (decoder j) ⟨i,bound⟩) a.regs), ∃ vs,
      ∀ c, OperandSites.evaluate (lookup (decoder j) ⟨i,bound⟩) a.regs ok c = some (.invoke vs) := by
  obtain ⟨_,bound,_,ok,vs,_,evaluated⟩ := arguments a j s t i ((same _ _ _).trans hit) entry
  exact ⟨bound,ok,vs,evaluated⟩

#print axioms defined
#print axioms arguments
#print axioms reverse
end
end NiuePay.InnerInvocation
