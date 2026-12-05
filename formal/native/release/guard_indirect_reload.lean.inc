namespace Norito.Release.GuardReload
open Norito.Release.Guards Norito.Release.GuardSha

def intBytes (m : Guards.Memory) (p : Int) : UInt8 := UInt8.ofBitVec (machineMemory m p)
def natBytes (m : Guards.Memory) (p : Nat) : UInt8 := intBytes m p

theorem int_view {a b : Guards.Memory} {slot : Int}
    (p : ∀ i : Int, 0 ≤ i → i < 8 → intBytes b (slot+i) = intBytes a (slot+i)) :
    SameGuard (machineMemory a) (machineMemory b) slot := by
  intro i pos bound
  simpa [intBytes] using congrArg UInt8.toBitVec (p i pos bound)

theorem nat_view {a b : Guards.Memory} {top depth : Nat} (frame : depth ≤ top)
    (p : ∀ i : Nat, i < 8 → natBytes b (top-depth+i) = natBytes a (top-depth+i)) :
    SameGuard (machineMemory a) (machineMemory b) ((top : Int)-depth) := by
  apply int_view
  intro i pos bound
  have h := p i.toNat (by omega)
  have idx : (((top-depth+i.toNat : Nat) : Int)) = (top : Int)-depth+i := by omega
  simpa only [natBytes, idx] using h

end Norito.Release.GuardReload
