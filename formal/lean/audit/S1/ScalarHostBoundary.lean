import ScalarHostVerifier

/-! The observed verifier may have its own syntax type, decoder,
    canonical writer, generator and arithmetic callback. Compare them
    only on the accepted certificate and the generated ordered rows.
    This requires no total agreement on unrelated inputs. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Verifier (G : Type) where
  read : Bytes → Option Cert
  encode : Cert → Option Bytes
  generate : Regenerate G
  answer : EvidenceReplay.Matrix → Weights → Bool

def Compared (calls : Calls) (target : Bytes → Option Cert) (expected : Expected)
    (bytes : Bytes) (prepared : Prepared) : Prop :=
  ∃ (G : Type) (v : Verifier G) (g : G),
    accept v.read v.encode v.generate v.answer expected g bytes = some () ∧
    ∀ c ms, v.read bytes = some c → v.encode c = some bytes →
      regen v.generate g c = some ms →
      target bytes = some c ∧ EvidenceWire.canonical c = some bytes ∧
      regen direct prepared c = some ms ∧
      ∀ m w, (m,w) ∈ ms.zip c.weights → v.answer m w = true → Host calls m w (.ok true)

variable {calls : Calls} {target : Bytes → Option Cert} {expected : Expected}
    {bytes : Bytes} {prepared : Prepared}

theorem compared (ok : Compared calls target expected bytes prepared) :
    Verified calls target expected bytes prepared := by
  obtain ⟨G,v,g,success,agree⟩ := ok
  obtain ⟨c,ms,h⟩ := EvidenceReplay.accepted _ _ _ _ _ _ _ success
  obtain ⟨decoded,canonical,generated,seen⟩ :=
    agree c ms h.decoded h.canonical h.regenerated
  have every : (ms.zip c.weights).all (fun (m,w) => v.answer m w) = true := by
    rw [List.all_eq_true]
    rintro ⟨m,w⟩ pair
    exact h.every m w pair
  refine ⟨v.answer,?_,?_⟩
  · simp [accept,guard,h.size,decoded,h.identity,matchesField,EvidenceSource.identityFields,
      canonical,generated,h.nonempty,h.count,every]
  intro cert other m w read regen
  cases Option.some.inj (decoded.symm.trans read)
  cases Option.some.inj (generated.symm.trans regen)
  exact seen m w

/-- The comparison demands precisely the consumed observations. A
    verifier already using the reference syntax needs no extra facts. -/
theorem equivalent :
    Compared calls target expected bytes prepared ↔ Verified calls target expected bytes prepared := by
  refine ⟨compared,?_⟩
  rintro ⟨answer,ok,seen⟩
  refine ⟨Prepared,⟨target,EvidenceWire.canonical,direct,answer⟩,prepared,ok,?_⟩
  intro c ms read encoded regen
  exact ⟨read,encoded,regen,fun m w => seen c ms m w read regen⟩

theorem noAgreement (bad : target bytes = none) :
    ¬ Compared calls target expected bytes prepared :=
  fun ok => decodeRequired bad (received (compared ok))

theorem missingRows : ¬ Compared calls target expected bytes none :=
  fun ok => preparationRequired (received (compared ok))

run_cmd do
  checkNativeProofAxioms ``compared
  checkNativeProofAxioms ``equivalent

end Makoto.S1.ScalarHost
