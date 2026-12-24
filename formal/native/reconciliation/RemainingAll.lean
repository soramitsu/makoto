import RemainingSpecial
namespace NiuePay.RemainingAll
open RemainingEffect RemainingRanges InnerChain InnerPaths InnerEntry
open InnerHandlers InnerRealized InnerEffects
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section

variable {ε : Type}

theorem reached (a : Environment State) (j : Fin 3909)
    (s t : Store (World State)) (i : Nat)
    (hit : InnerEntry.run a j s true = (t,.out (.call i))) (entry : fetch a j)
    (b : Binding) (bound : bindings[(decoder j).offset+i]? = some (some b))
    (sp : Nat) (left right : Nat → Nat) (x : InnerEnable.Input) (take : InnerEnable.Transfer ε)
    (feature : (x.sme || x.sve) = true) :
    InnerEntry.run a j s false = (t,.out (.call i)) ∧
    b.decoder = (decoder j).name ∧ b.localIndex = i ∧ b.target.name = (decoder j).target ∧
    ∃ (lt : i < (decoder j).count),
      let p := InnerJoin.lookup (decoder j) ⟨i,lt⟩
      b.program = p.index.val ∧
      ∃ (ok : OperandSites.atCall p a.regs) (args : Args) (after : Outcome (InnerEnable.Fault ε))
        (e : InnerReturns.Exit),
        args.length = b.target.arity ∧ valid args b.target.source ∧
        (∀ c, OperandSites.evaluate p a.regs ok c = some (.invoke args)) ∧
        execute false b.target args sp left x take t.state.2 = some after ∧
        execute true b.target args sp right x take t.state.2 = some after ∧
        InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
        InnerReturns.resume id e (raised after) after = (raised after,after) := by
  by_cases ordinaryCall : ordinary b = true
  · exact RemainingExtension.reached a j s t i hit entry b bound ordinaryCall sp left right x take feature
  · exact RemainingEffect.reached a j s t i hit entry b bound
      (RemainingSpecial.certified a.regs (decoder j) i b bound ordinaryCall)
      sp left right x take feature

#print axioms reached
end
end NiuePay.RemainingAll
