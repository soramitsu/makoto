import RetailWalk

/-! Decode a checkpoint without a hypothesis about the computed
trajectory. The input of Corresponds is the independent history wire
image and a published checkpoint, never an interpreter state. -/
namespace NiuePay.RetailWire
open SegmentReplay (View Addr)
open SegmentRetail (onStack onResult)
open RetailRunner (State little snapshot)
open RetailBackend (values)
open RetailRefinement (view Valid)
open RetailISA (registers)
open RetailDelta (unpacked owner)
open RetailDecode (field cut mask)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def slice (h : ByteArray) (p : Nat) (a : Addr) : Option (BitVec 8) :=
  if a.toNat < 0x310000000 then
    ((h.extract (p+784) (p+4880)).data[a.toNat-0x30ffff000]?).map UInt8.toBitVec
  else
    ((h.extract (p+4880) (p+4976)).data[a.toNat-0x330000fa0]?).map UInt8.toBitVec

structure Corresponds (h : ByteArray) (p : Nat) (v : View) : Prop where
  pc : little h p 8 = v.pc.toNat
  regs : ∀ i, i < 97 → little h (p+8+i*8) 8 = unpacked (registers v) i
  buffers : ∀ a, onStack a ∨ onResult a → slice h p a = v.mem a

theorem vector (v : View) (i : Fin 32) (k : Nat) (hk : k < 2) :
    unpacked (registers v) (33+2*i.val+k) =
      (v.q i).toNat / 2^(64*k) % 2^64 := by
  let n := 33+2*i.val+k
  have a : owner n = 33+i.val := by unfold owner; dsimp [n]; split <;> omega
  have b : (n-33)%2 = k := by dsimp [n]; omega
  have c : registers v (33+i.val) = (v.q i).toNat := by
    simp [registers,show ¬33+i.val < 31 by omega,show 33+i.val ≠ 31 by omega,
          show 33+i.val ≠ 32 by omega,i.isLt]
  change unpacked (registers v) n = _
  simp only [unpacked,a,c,show ¬n < 32 by dsimp [n]; omega,↓reduceIte,
    show (n == 32) = false by simp [show n ≠ 32 by dsimp [n]; omega],
    Bool.false_eq_true,b,field,cut,mask,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

theorem recover {x y : View}
    (equal : ∀ i, i < 97 → unpacked (registers x) i = unpacked (registers y) i) :
    x.sp = y.sp ∧ x.nzcv = y.nzcv ∧ x.x = y.x ∧ x.q = y.q := by
  refine ⟨BitVec.eq_of_toNat_eq (equal 31 (by decide)),?_,?_,?_⟩
  · have f := equal 32 (by decide)
    change x.nzcv.toNat <<< 28 = y.nzcv.toNat <<< 28 at f
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftLeft_eq] at f
    omega
  · funext i
    have a := equal i.val (by omega)
    apply BitVec.eq_of_toNat_eq
    simpa [unpacked,owner,registers,show i.val < 33 by omega,show i.val < 32 by omega,i.isLt] using a
  · funext i
    have lo := equal (33+2*i.val+0) (by omega)
    have hi := equal (33+2*i.val+1) (by omega)
    rw [vector _ i 0 (by decide),vector _ i 0 (by decide)] at lo
    rw [vector _ i 1 (by decide),vector _ i 1 (by decide)] at hi
    apply BitVec.eq_of_toNat_eq
    have hx := (x.q i).isLt
    have hy := (y.q i).isLt
    simp only [Nat.mul_zero,Nat.mul_one,Nat.pow_zero,Nat.div_one] at lo hi
    omega

theorem snapshotSound {s : State} {h : ByteArray} {p : Nat} {v : View}
    (known : Corresponds h p v) (valid : Valid s.toState)
    (stack : s.regions[0]?.map RetailBytes.Region.lo = some 0x30ffff000)
    (output : s.regions[1]?.map RetailBytes.Region.lo = some 0x330000fa0)
    (ok : snapshot s h p = true) : ContinuousRetail.Snapshot (view s.toState) v := by
  simp only [snapshot,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨pc,regs⟩,savedStack⟩,savedResult⟩ := ok
  have regEq (i : Nat) (hi : i < 97) :
      unpacked (registers (view s.toState)) i = unpacked (registers v) i := by
    rw [RetailRefinement.slots valid,← regs i hi,known.regs i hi]
  obtain ⟨sp,flags,gpr,q⟩ := recover regEq
  refine ⟨?_,sp,flags,gpr,q,?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact (Nat.mod_eq_of_lt valid.1).trans (pc.symm.trans known.pc)
  · intro a mem
    rw [← known.buffers a mem]
    change (RetailBytes.readByte s.regions a.toNat).map UInt8.toBitVec = _
    obtain ⟨st,sl,sa⟩ := Option.map_eq_some_iff.mp stack
    obtain ⟨out,ol,oa⟩ := Option.map_eq_some_iff.mp output
    rw [sl,Option.map_some,Option.some.injEq] at savedStack
    rw [ol,Option.map_some,Option.some.injEq] at savedResult
    rcases mem with hs | ho
    · unfold onStack at hs
      have loc : RetailBytes.region a.toNat = 0 := by
        unfold RetailBytes.region
        repeat' first | omega | split
      simp only [RetailBytes.readByte,loc,sl,sa,hs.1,↓reduceIte,slice,hs.2,← savedStack]
      rfl
    · unfold onResult at ho
      have loc : RetailBytes.region a.toNat = 1 := by
        unfold RetailBytes.region
        repeat' first | omega | split
      simp only [RetailBytes.readByte,loc,ol,oa,ho.1,↓reduceIte,slice,
        show ¬a.toNat < 0x310000000 by omega,← savedResult]
      rfl

#print axioms vector
#print axioms recover
#print axioms snapshotSound
end NiuePay.RetailWire
