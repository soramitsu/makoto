import audit.NativeProof.MixedReceipt
import audit.NativeProof.SchedulerPruned

namespace NativeProof.PrunedReceipt
open EvidenceReplay DirectAffineGoal MixedDeclarations RawGround Scheduler

/-- Translate the Ukehi goal supplied to replay_cuts. In the production
pruned route this is the output of abstraction::prepare. -/
def prepare (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat)
    (cs : List Nat) (hints : Hints) (fuel : Nat) : Option (Nat × Branches) := do
  let table ← MixedDeclarations.initialize ds ps.length
  if !MixedVisitLimits.eligible claim ps then none else
  let p ← MixedParser.formula depth table claim
  let hs ← MixedGoal.parsePremises depth table ps
  let (mid,i) ← MixedScalar.run table maxVars p.val (BinderTrace.initial ds.length maxVars)
  let (out,rs) ← MixedGoal.premises table maxVars hs mid
  let cols := SparseGoal.projectedColumns out
  let rows ← SchedulerPruned.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes)
    (.accepted i) (MixedGoal.hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0)))
    cs hints (min ds.length maxVars) fuel cols
  return (cols.length,rows)

theorem prepare_agrees (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat)
    (cs : List Nat) (hints : Hints) (fuel w : Nat) (rows : Branches)
    (ok : prepare ds claim ps depth cs hints fuel = some (w,rows)) :
    MixedGoal.prepareSource ds claim ps depth (.replay cs) hints fuel = some (w,rows) := by
  cases ready : MixedVisitLimits.eligible claim ps with
  | false => simp [prepare,ready,bind] at ok
  | true =>
    simp only [prepare,ready,Bool.not_true,Bool.false_eq_true,if_false,bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨table,init,p,formula,hs,prem,⟨mid,i⟩,first,⟨out,rs⟩,rest,raw,ran,ret⟩ := ok
    have sched := SchedulerPruned.lower_agrees _ _ _ _ _ _ _ _ _ _ ran
    simpa only [MixedGoal.prepareSource,init,ready,if_true,MixedGoal.fromRaw,formula,prem,
      MixedGoal.translate,first,rest,bind,Option.bind_some,sched,Option.pure_def,Option.some.injEq] using ret

private abbrev Prepared := List (BitVec 32) → Option (Nat × Branches)

private def route : Regenerate Prepared where
  tree := fun _ _ _ => none
  components := fun _ _ => none
  leaf := fun _ _ => none
  pruned := fun g cuts => do
    let (w,rows) ← g cuts
    MixedReceipt.pack w rows

private theorem regenerated (g : Prepared) (c : Cert) (ms : List Matrix)
    (ok : regen route g c = some ms) :
    c.translation = .pruned ∧ c.cuts ≠ [] ∧ ∃ w rs, g c.cuts = some (w,rs) ∧ MixedReceipt.pack w rs = some ms := by
  cases path : EvidenceSource.kind c.translation <;>
    simp only [regen,path,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := ok; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := ok; cases bad
  case leaf => obtain ⟨_,_,_,_,_,_,bad⟩ := ok; cases bad
  case pruned =>
    obtain ⟨_,_,_,_,_,shape,⟨w,rs⟩,hg,hp⟩ := ok
    have tag : c.translation = .pruned := by cases h : c.translation <;> simp_all [EvidenceSource.kind]
    have parts : c.parts = [] ∧ c.cuts ≠ [] := by simpa [guard] using shape
    exact ⟨tag,parts.2,w,rs,hg,hp⟩

def replaySource (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat) (hints : Hints) (fuel : Nat)
    (k : Kernel) (kernelFuel : Nat) (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes) :=
  EvidenceReplay.accept read EvidenceWire.canonical route (MixedReceipt.invoke k kernelFuel) expected
    (fun cs => prepare ds claim ps depth (cs.map BitVec.toNat) hints fuel) bytes

/-- Assemble an accepting canonical pruned receipt from the checked rows and
their exact ordered weights, without evaluating the arithmetic call again. -/
theorem checked_replay (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat) (hints : Hints) (fuel : Nat)
    (k : Kernel) (kernelFuel : Nat) (read : Bytes → Option Cert) (bytes : Bytes) (c : Cert)
    (decoded : read bytes = some c) (canonical : EvidenceWire.canonical c = some bytes)
    (sel : c.translation = .pruned) (parts : c.parts = []) (steps : c.steps = []) (nonempty : c.cuts ≠ [])
    (w : Nat) (rows : Branches) (ran : prepare ds claim ps depth (c.cuts.map BitVec.toNat) hints fuel = some (w,rows))
    (passed : MixedReceipt.check k kernelFuel w rows c.weights = true) :
    replaySource ds claim ps depth hints fuel k kernelFuel read c.toExpected bytes = some () := by
  cases packed : MixedReceipt.pack w rows with
  | none => simp [MixedReceipt.check,packed] at passed
  | some ms =>
    simp only [MixedReceipt.check,packed] at passed
    change (!ms.isEmpty && ms.length == c.weights.length &&
      c.weights.all (fun ws => ws.all (fun weight => weight.toNat < 2^63)) &&
      (ms.zip c.weights).all (fun (m,ws) => MixedReceipt.invoke k kernelFuel m ws)) = true at passed
    obtain ⟨⟨shape,_⟩,all⟩ := Bool.and_eq_true_iff.mp passed |>.imp_left Bool.and_eq_true_iff.mp
    have size : bytes.length ≤ EvidenceSource.byteLimit := by
      simp only [EvidenceWire.canonical,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at canonical
      obtain ⟨_,_,_,ok,rfl⟩ := canonical
      simpa [guard] using ok
    have regenOK : regen route (fun cs => prepare ds claim ps depth (cs.map BitVec.toNat) hints fuel) c = some ms := by
      simp [regen,route,sel,EvidenceSource.kind,steps,parts,nonempty,guard,ran,packed]
    have identity : EvidenceSource.identityFields.all (matchesField c.toExpected c.toExpected) = true := by
      simp [EvidenceSource.identityFields,matchesField]
    simp only [replaySource,accept,size,decoded,canonical,regenOK,identity,shape,all,beq_self_eq_true,
      guard,↓reduceIte,bind,Option.bind_some,Option.pure_def]

theorem contents (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat) (hints : Hints) (fuel : Nat)
    (k : Kernel) (kernelFuel : Nat) (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes)
    (ok : replaySource ds claim ps depth hints fuel k kernelFuel read expected bytes = some ()) :
    ∃ c w rows, read bytes = some c ∧ c.toExpected = expected ∧ bytes = EvidenceWire.render c ∧
      c.translation = .pruned ∧ c.cuts ≠ [] ∧ prepare ds claim ps depth (c.cuts.map BitVec.toNat) hints fuel = some (w,rows) ∧
      MixedReceipt.check k kernelFuel w rows c.weights = true := by
  obtain ⟨c,ms,h,canonical,range⟩ := EvidenceWire.serialized read route (MixedReceipt.invoke k kernelFuel) expected _ bytes ok
  obtain ⟨selector,hasCuts,w,rows,ran,packed⟩ := regenerated _ _ ms h.regenerated
  refine ⟨c,w,rows,h.decoded,h.identity,canonical,selector,hasCuts,ran,?_⟩
  unfold MixedReceipt.check
  rw [packed]
  change (!ms.isEmpty && ms.length == c.weights.length &&
    c.weights.all (fun ws => ws.all (fun weight => weight.toNat < 2^63)) &&
    (ms.zip c.weights).all (fun (m,ws) => MixedReceipt.invoke k kernelFuel m ws)) = true
  simpa using And.intro (And.intro (And.intro h.nonempty h.count) range) h.every

theorem checked_bytes (ds : List Decl) (claim : Raw) (ps : List Raw) (depth : Nat) (hints : Hints) (fuel : Nat)
    (k : Kernel) (kernelFuel : Nat) (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes)
    (ok : replaySource ds claim ps depth hints fuel k kernelFuel read expected bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : Typed ds rho)
    (holds : ∀ p ∈ ps, DirectFormula.original depth p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    DirectFormula.original depth claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  obtain ⟨c,w,rows,_,_,_,_,_,ran,passed⟩ := contents _ _ _ _ _ _ _ _ _ _ _ ok
  exact MixedReceipt.checked_source ds claim ps depth (.replay (c.cuts.map BitVec.toNat)) hints fuel w rows
    (prepare_agrees _ _ _ _ _ _ _ _ _ ran) k kernelFuel c.weights passed rho typed holds

end NativeProof.PrunedReceipt
