import DataCallScanBytes
import DataCallScanFixed
import DataCallStoreFixedRun

/-! A valid swap on the three-byte array needs no argument-specific
    path certificate. The one-past index has the same syntax and
    static checks, and fails its generated precondition. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace FixedSwap

theorem certified {xs : List UInt8} (len : xs.length = 3) (b : Budget) (n : Nat) :
    (∀ q, Represents (wire false) q ↔ q = program false) ∧
    ((∃ out, Calls.entryAt 256 (wire false) 1 (values xs) b n = .success out ∧
      Ensures (program false) 1 (values xs) b n out ∧
      Lengths (program false) (caller false) (values xs) out) ∨
    ∃ why i ticks, Calls.entryAt 256 (wire false) 1 (values xs) b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  exact Scan.fromBytes (code := body false) (decoded false) (accepted false)
    rfl rfl (admissible len false) (declarations false) verified

theorem result {xs : List UInt8} {b : Budget} {n : Nat}
    (len : xs.length = 3) (depth : 0 < b.depth) (room : 2 ≤ b.steps) (fuel : 2 ≤ n) :
    (∀ q, Represents (wire false) q ↔ q = program false) ∧
    ∃ out, Calls.entryAt 256 (wire false) 1 (values xs) b n = .success out ∧
      Ensures (program false) 1 (values xs) b n out ∧
      Lengths (program false) (caller false) (values xs) out ∧
      out.state.ticks = 2 ∧ out.value = unit ∧ out.memory.live.store.locals = values xs.reverse ∧
      xs.reverse.Perm xs ∧ xs.reverse[0]? = xs[2]? ∧ xs.reverse[1]? = xs[1]? ∧
      xs.reverse[2]? = xs[0]? := by
  have ran := success len depth room fuel
  obtain ⟨unique,outcome⟩ := certified len b n
  rcases outcome with ⟨out,ok,guarantee,kept⟩ | ⟨_,_,_,stop,_⟩
  · rw [ran] at ok
    cases ok
    exact ⟨unique,_,ran,guarantee,kept,permutation len b⟩
  · rw [ran] at stop
    cases stop

#print axioms result
#print axioms certified
end FixedSwap
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
