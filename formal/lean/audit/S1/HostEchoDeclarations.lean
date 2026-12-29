import HostTranscriptDeclarations
import EchoProgramRelease

/-! Echo has extra refinement duties in two positive and two negative
    statistics examples. The scalar-only declaration predicate is false
    on this release, independently of any execution or resource budget. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo
open Schema Raw.Full Raw.Full.Goal HostLive.StaticFlow
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {p : Schema.Program}

theorem declarations [m : Meaning] (ok : EchoDeclarations.Bundle p) (eqs : Follows p m) :
    TranscriptDeclarations p := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨qs,made,_,_,valid⟩ := ok.specs.each i hi
    exact ⟨qs,made,valid⟩
  · intro i hi
    simp [ok.noLemmas] at hi
  · intro e he
    obtain ⟨ds,q,made,_⟩ := ok.contracts eqs he (fun _ => .unit)
    refine ⟨ds,q,made,fun ρ => ?_⟩
    obtain ⟨ds',q',other,pass⟩ := ok.contracts eqs he ρ
    rw [made] at other
    cases other
    exact pass

theorem notScalar [Meaning] (ok : EchoDeclarations.Bundle p) : ¬ExampleGoals.Scalar.Verified p := by
  intro signed
  obtain ⟨gs,checked⟩ := ok.examples
  have all := ExampleGoals.onlyExampleTags signed checked.generated
  rw [checked.ordered] at all
  have bad := all [.refinement,.example,.example] (by decide) .refinement (by simp)
  contradiction

theorem noCertification {bs : List UInt8} (ok : EchoDeclarations.Bundle p) : ¬Certified bs p := by
  intro cert
  obtain ⟨m,_,decl,_⟩ := cert.witness
  exact @notScalar p m ok decl.2.2

theorem release {bs : List UInt8} (ok : EchoProgram.release bs = true) :
    ∃ p, (∀ q, Raw.Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧
      (∀ m, Follows p m → @TranscriptDeclarations m p) ∧ ¬Certified bs p := by
  obtain ⟨p,same,done⟩ := EchoProgram.certified ok
  exact ⟨p,same,done,fun _ h => declarations done.declarations h,noCertification done.declarations⟩

end Makoto.S1.HostReserve.VC.Package.Echo
