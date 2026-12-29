import HostTlsWhole
import HostSourceReserve

/-! The five ordinary TLS bodies also run in the allocation model. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsCover
open Schema Raw Full Goal HostReserve
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program}

theorem declarations (cover : Cover p) : Bridge.declarations p = true := by
  apply SourceReserve.declarations
  intro i f code idx body
  rcases cover.bodies i f code idx body with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨g,info⟩ := cover.credentialSize
    rw [info.fn] at idx
    cases idx
    exact info.ordinary
  · obtain ⟨g,info⟩ := cover.credential
    rw [info.fn] at idx
    cases idx
    exact info.ordinary
  · obtain ⟨g,info⟩ := cover.upgrade
    rw [info.fn] at idx
    cases idx
    exact info.ordinary
  · obtain ⟨g,info⟩ := cover.serve
    rw [info.fn] at idx
    cases idx
    exact info.ordinary
  · obtain ⟨g,info⟩ := cover.main
    rw [info.fn] at idx
    cases idx
    exact info.ordinary

variable [Meaning]

theorem reserve (cover : Cover p) (runs : Uniform p) (next : Nat) :
    VC.Package.AllGoals p next ∧ VC.Package.Correct p next :=
  SourceReserve.reserve (declarations cover) runs next

theorem reserveCorrect {bs : List UInt8} (ok : TlsWhole.verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧
      ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  obtain ⟨p,unique,bundle,checked⟩ := TlsWhole.certified ok
  exact ⟨p,unique,reserve bundle.cover checked.1⟩

#print axioms declarations
#print axioms reserve
#print axioms reserveCorrect
end Makoto.S1.HostLive.StaticFlow.TlsCover
