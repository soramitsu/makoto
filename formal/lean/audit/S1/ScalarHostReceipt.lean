import ScalarHostMatrices

/-! A direct certificate retains its bytes, identity, selector, cuts,
    steps and parts checks. For every regenerated matrix the host
    must have accepted the corresponding signed input and weights. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Prepared := Option (Nat × Branches)

def Received (calls : Calls) (read : Bytes → Option Cert) (expected : Expected)
    (bytes : Bytes) (prepared : Prepared) : Prop :=
  ∃ c w rows ms,
    read bytes = some c ∧ c.toExpected = expected ∧ EvidenceWire.canonical c = some bytes ∧
    c.translation = .direct ∧ c.cuts = [] ∧ c.steps = [] ∧ c.parts = [] ∧
    prepared = some (w,rows) ∧ MixedReceipt.pack w rows = some ms ∧
    ms ≠ [] ∧ Batch calls ms c.weights

variable {calls : Calls} {read : Bytes → Option Cert} {expected : Expected}
  {bytes : Bytes} {prepared : Prepared} {c : Cert}

/-- Definitionally the direct rule used in MixedReceipt.replayPrepared.
    The equivalence is checked at the application of the transport theorem. -/
def direct : Regenerate Prepared where
  tree := fun _ _ _ => none
  pruned := fun _ _ => none
  components := fun _ _ => none
  leaf := fun sel prepared => do
    guard (sel = .direct)
    let (w,rs) ← prepared
    MixedReceipt.pack w rs

theorem size (encoded : EvidenceWire.canonical c = some bytes) :
    bytes.length ≤ EvidenceSource.byteLimit := by
  simp only [EvidenceWire.canonical,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at encoded
  obtain ⟨_,_,_,bound,rfl⟩ := encoded
  simpa [guard] using bound

theorem transport (s : Source calls)
    (observed : Received calls read expected bytes prepared) :
    ∃ needed, ∀ fuel, needed ≤ fuel →
      MixedReceipt.replayPrepared prepared s.kernel fuel read expected bytes = some () := by
  obtain ⟨c,w,rows,ms,decoded,identity,canonical,selector,cuts,steps,parts,
    ready,packed,nonempty,batch⟩ := observed
  obtain ⟨needed,each⟩ := enough s batch
  refine ⟨needed,?_⟩
  intro fuel fit
  have regenOk : regen direct prepared c = some ms := by
    simp [regen,selector,cuts,steps,parts,EvidenceSource.kind,direct,guard,ready,packed]
  have length := aligned batch
  have checked := each fuel fit
  change accept read EvidenceWire.canonical direct (MixedReceipt.invoke s.kernel fuel)
      expected prepared bytes = some ()
  simp [accept,guard,size canonical,decoded,identity,matchesField,EvidenceSource.identityFields,
    canonical,regenOk,nonempty,length,checked]

theorem decodeRequired (bad : read bytes = none) : ¬Received calls read expected bytes prepared := by
  rintro ⟨c,_,_,_,decoded,_⟩
  rw [bad] at decoded
  contradiction

theorem preparationRequired : ¬Received calls read expected bytes none := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,bad,_⟩
  contradiction

theorem selectorRequired (decoded : read bytes = some c)
    (bad : c.translation ≠ .direct ∨ c.cuts ≠ [] ∨ c.steps ≠ [] ∨ c.parts ≠ []) :
    ¬Received calls read expected bytes prepared := by
  rintro ⟨cert,_,_,_,found,_,_,tr,cuts,steps,parts,_⟩
  cases Option.some.inj (decoded.symm.trans found)
  simp [tr,cuts,steps,parts] at bad

theorem originalIdentity (decoded : read bytes = some c)
    (bad : c.toExpected ≠ expected ∨ EvidenceWire.canonical c ≠ some bytes) :
    ¬Received calls read expected bytes prepared := by
  rintro ⟨cert,_,_,_,found,id,encoded,_⟩
  cases Option.some.inj (decoded.symm.trans found)
  simp [id,encoded] at bad

run_cmd do
  checkNativeProofAxioms ``transport

end Makoto.S1.ScalarHost
