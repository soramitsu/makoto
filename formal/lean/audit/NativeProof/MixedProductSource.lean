import audit.NativeProof.MixedProductPremises
import audit.NativeProof.MixedReceipt

namespace NativeProof.MixedProductPremises
open BinderRead MixedDeclarations RawGround DirectFormula DirectAffineGoal MixedScalarRaw

/-- Start from the ordered declarations and actual raw claim and hypotheses.
Parsing qualifies both factors and the outer comparison before visiting the
claim and performing the stateful hypothesis pass. -/
def prepare (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel : Nat) := do
  let bound ← MixedDeclarations.initialize ds ps.length
  let term ← MixedParser.formula depth bound claim
  let premises ← MixedGoal.parsePremises depth bound ps
  translate ds.length maxVars bound term.val premises cuts hints fuel

theorem checked_source (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat)
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : prepare ds claim ps depth cuts hints fuel = some (w,rows))
    (k : Kernel) (accepted : Accepted k w rows)
    (rho : Nat → Source α) (typed : MixedDeclarations.Typed ds rho)
    (holds : ∀ p ∈ ps, original depth p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    original depth claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  cases init : MixedDeclarations.initialize ds ps.length with
  | none => simp [prepare,init] at ran
  | some bound =>
    rw [MixedGoal.sourceEnv_initialized ds ps.length bound init rho] at holds ⊢
    cases first : MixedParser.formula depth bound claim with
    | none => simp [prepare,init,first] at ran
    | some term =>
      cases parsed : MixedGoal.parsePremises depth bound ps with
      | none => simp [prepare,init,first,parsed] at ran
      | some ts =>
        obtain ⟨order,safe⟩ := MixedGoal.inputs_exact depth bound ps ts parsed
        rw [←term.property.1]
        apply original_value depth bound rho term.val true term.property.2
        apply certified ds.length maxVars bound term.val ts cuts hints fuel w rows
          (by simpa [prepare,init,first,parsed] using ran) k accepted rho (declarations init typed)
        intro p mem v hv
        have source := original_value depth bound rho p v (safe p mem) hv
        have member : raw p ∈ ps := order ▸ List.mem_map_of_mem mem
        rw [holds _ member] at source
        simpa [ofSort] using source.symm

/-- Replay the canonical direct certificate on the regenerated matrices,
including the columns allocated by the omitted product's operands. -/
theorem checked_bytes (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat)
    (hints : Scheduler.Hints) (fuel : Nat) (k : Kernel) (kernelFuel : Nat)
    (read : EvidenceReplay.Bytes → Option EvidenceReplay.Cert) (expected : EvidenceReplay.Expected)
    (bytes : EvidenceReplay.Bytes)
    (ok : MixedReceipt.replayPrepared (prepare ds claim ps depth .disabled hints fuel) k kernelFuel
      read expected bytes = some ())
    (rho : Nat → Source α) (typed : MixedDeclarations.Typed ds rho)
    (holds : ∀ p ∈ ps, original depth p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    original depth claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  obtain ⟨c,w,rows,_,_,_,_,ran,passed⟩ := MixedReceipt.prepared_contents _ k kernelFuel read expected bytes ok
  exact checked_source ds claim ps depth .disabled hints fuel w rows ran k
    (MixedReceipt.accepted k kernelFuel w rows c.weights passed) rho typed holds

end NativeProof.MixedProductPremises
