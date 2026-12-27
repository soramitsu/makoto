import HostHeapFinite
import OctetComplete
import EscapeComplete

/-! Two closed Core tables, one with guarded evidence for a reader and
    the other with hypothesis evidence. Reuse the exact table proofs. -/
namespace Makoto.S1.HostLive.Machine.VC.Finite
open Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem octet [Meaning] :
    (∀ q, Raw.Represents Cert.Octet.core q ↔ q = Cert.Octet.program) ∧
    settled conditions Cert.Octet.program ∧ settled satisfies Cert.Octet.program := by
  obtain ⟨unique,ok⟩ := Cert.Octet.complete
  have goals := generated (p := Cert.Octet.program) rfl ok
  exact ⟨unique,goals,sound goals⟩

theorem escape [Meaning] :
    (∀ q, Raw.Represents Package.Escape.core q ↔ q = Package.Escape.program) ∧
    settled conditions Package.Escape.program ∧ settled satisfies Package.Escape.program := by
  obtain ⟨unique,ok⟩ := Package.Escape.complete
  have goals := generated (p := Package.Escape.program) rfl ok
  exact ⟨unique,goals,sound goals⟩

theorem octetHeap [Meaning] (next : Nat) :
    settled (HostReserve.Bridge.judge HostReserve.VC.satisfies next) Cert.Octet.program :=
  (HostReserve.Bridge.ofConditions next rfl octet.2.1).2

theorem escapeHeap [Meaning] (next : Nat) :
    settled (HostReserve.Bridge.judge HostReserve.VC.satisfies next) Package.Escape.program :=
  (HostReserve.Bridge.ofConditions next rfl escape.2.1).2

#print axioms octetHeap
#print axioms escapeHeap
#print axioms octet
#print axioms escape
end Makoto.S1.HostLive.Machine.VC.Finite
