import HostMixedPrintedObserver
import DataPackageFiles

/-! Tie every receipt in the supplied order to exactly one Ukehi question.
    The expected profile and Ofuda base are external inputs. A successful
    syntax check here does not establish the truth of any question. -/

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts
open NativeProof EvidenceReplay

def expected (profile : String) (base : Bytes) (row : Observed) : Option Expected := do
  let goal ← EvidenceRead.digest (.str row.digest)
  return ⟨profile,base,row.key.id,goal⟩

def receive (doc : Document) (profile : String) (base : Bytes) (raw : List Bytes) :
    Option (List EvidenceReplay.Cert) := do
  let asks ← doc.goals.mapM (expected profile base)
  let certs ← raw.mapM EvidenceRead.read
  guard (certs.map (·.toExpected) = asks)
  return certs

theorem receivedAt {doc : Document} {profile : String} {base : Bytes} {raw : List Bytes}
    {certs : List EvidenceReplay.Cert} {n : Nat} {q : Observed}
    (ok : receive doc profile base raw = some certs) (pos : doc.goals[n]? = some q) :
    ∃ bs c goal, raw[n]? = some bs ∧ certs[n]? = some c ∧
      EvidenceRead.read bs = some c ∧ EvidenceWire.canonical c = some bs ∧
      EvidenceRead.digest (.str q.digest) = some goal ∧
      c.toExpected = ⟨profile,base,q.key.id,goal⟩ := by
  simp only [receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,asks,_,read,_,same,rfl⟩ := ok
  obtain ⟨_,atGoal,made⟩ := (indexed asks).indexed _ _ pos
  rw [← same,List.getElem?_map] at atGoal
  obtain ⟨c,atCert,rfl⟩ := Option.map_eq_some_iff.mp atGoal
  simp only [expected,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at made
  obtain ⟨goal,parsed,eq⟩ := made
  have bound : n < raw.length := by
    rw [← (indexed read).size]
    exact (List.getElem?_eq_some_iff.mp atCert).choose
  have atRaw := List.getElem?_eq_getElem bound
  obtain ⟨_,other,pass⟩ := (indexed read).indexed n _ atRaw
  cases Option.some.inj (atCert.symm.trans other)
  exact ⟨_,c,goal,atRaw,atCert,pass,EvidenceRead.exact_bytes _ _ pass,parsed,eq.symm⟩

def dutyOf : Ukehi.Claim → Obligation
  | .obligation g => g
  | .example t => ⟨none,.specWf,[],[],t⟩

theorem asDuty [Meaning] {p : Schema.Program} {g : Ukehi.Claim} :
    (dutyOf g).Valid p ↔ g.valid p := by
  cases g with
  | obligation => rfl
  | «example» => simp [dutyOf,Obligation.Valid,Ukehi.Claim.valid]

end Receipts

#print axioms Receipts.receivedAt
#print axioms Receipts.asDuty
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
