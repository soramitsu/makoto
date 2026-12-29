@1@open Norito.Release.ShaSlot Norito.Release.StoreEffects
namespace ShaSlot@0@
set_option maxRecDepth 100000
set_option maxHeartbeats 0
@2@theorem complete : check program @0@ @3@ entry = true := by rw [start]; exact good0
theorem allStores {s o st} (reachable : Reaches program entry s) (fetched : program[s.pc]? = some o)
    (stored : o.store = some st) : fits @0@ s.regs st = true := by
  obtain ⟨_,ok⟩ := allSteps complete reachable
  simpa [stored] using current ok fetched
theorem preservesSpill {loaded input ctrl now o s} (loadedWords : lift insns = some loaded) (state stack top : Nat)
    (base : input 0 = BitVec.ofNat 64 state) (sp : input 31 = BitVec.ofNat 64 stack)
    (path : PhysicalPath loaded input ctrl now) (fetch : loaded[now.pc]? = some o)
    (stored : o.store = some s) (stackBelow : stack ≤ top-8) (stackMapped : stack ≤ 2^64)
    (stateMapped : state+@0@ ≤ 2^64) (privateMapped : @4@ ≤ stack)
    (separate : state+@0@ ≤ top-8 ∨ top ≤ state) (vec : Nat → BitVec 128)
    (m : Norito.Release.Guards.Memory) (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) :
    execute s now.reg vec (now.reg 31) m p = m p :=
  by
    have eq : loaded = program := Option.some.inj (loadedWords.symm.trans decoded)
    subst loaded
    exact nativeSaved complete state stack top base sp path fetch stored stackBelow stackMapped
      stateMapped privateMapped separate vec m p lo hi
#print axioms preservesSpill
theorem changedStillDecodes : changed.size = program.size ∧ 0 < changed.size := by decide +kernel
theorem changedRejected : check changed @0@ @3@ entry = false := by rw [start]; exact bad0
#print axioms allStores
#print axioms changedRejected
end ShaSlot@0@
