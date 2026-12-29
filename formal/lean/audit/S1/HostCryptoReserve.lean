import HostCryptoRun
import HostSourceReserve

/-! Apply the allocation rule to all 4 checked Crypto bodies. -/
namespace Makoto.S1.HostLive.StaticFlow.CryptoCover
open Schema Raw Full Goal HostReserve
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program}

theorem declarations (cover : Cover p) : Bridge.declarations p = true := by
  apply SourceReserve.declarations
  intro i f code idx body
  rcases cover.bodies i f code idx body with rfl | rfl | rfl | rfl
  · obtain ⟨g,info⟩ := cover.vectors
    rw [info.fn] at idx
    cases idx
    exact info.ordinary
  · obtain ⟨g,info⟩ := cover.sign
    rw [info.fn] at idx
    cases idx
    exact info.ordinary
  · obtain ⟨g,info⟩ := cover.signPrefix
    rw [info.fn] at idx
    cases idx
    exact info.ordinary
  · obtain ⟨g,info⟩ := cover.main
    rw [info.fn] at idx
    cases idx
    exact info.ordinary

variable [Meaning]

theorem reserve (cover : Cover p) (runs : Uniform p) (next : Nat) :
    VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  apply SourceReserve.reserve (declarations cover) _ next
  exact runs

theorem reserveCorrect {bs : List UInt8} (ok : CryptoRun.verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧
      ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  obtain ⟨p,unique,cover,_,_,checked⟩ := CryptoRun.certified ok
  exact ⟨p,unique,reserve cover checked.1⟩

#print axioms declarations
#print axioms reserve
#print axioms reserveCorrect
end Makoto.S1.HostLive.StaticFlow.CryptoCover
