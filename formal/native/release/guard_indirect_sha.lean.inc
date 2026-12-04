namespace Norito.Release.GuardSha
open Norito.Native.Flow Norito.Native.ShaLoans

/-- Decode the same X29-relative eight bytes written at entry and read at exit. -/
def spill (store load : Nat) (frame : Int) : Option Int := do
  guard (store &&& 0xffe00fe0 == 0xf80003a0 && load &&& 0xffe00fe0 == 0xf84003a0)
  guard (bits store 12 9 == bits load 12 9)
  return frame + signed (bits store 12 9) 9

abbrev Memory := Int → BitVec 8

/-- The compressor can write below its incoming SP and inside the mutable state loan. -/
def CompressorWrites (before after : Memory) (sp state width : Int) :=
  ∀ p, sp ≤ p → (p < state ∨ state + width ≤ p) → after p = before p

def SameGuard (before after : Memory) (guard : Int) :=
  ∀ i : Int, 0 ≤ i → i < 8 → after (guard+i) = before (guard+i)

/-- Embed byte addresses back into the release guard model's machine addresses. -/
def machineMemory (m : Guards.Memory) : Memory := fun p =>
  if 0 ≤ p ∧ p < 2^64 then m (BitVec.ofInt 64 p) else 0

theorem savedWord_unchanged {before after : Guards.Memory} {slot : Int}
    (valid : 0 ≤ slot ∧ slot+8 ≤ 2^64)
    (h : SameGuard (machineMemory before) (machineMemory after) slot) :
    Guards.load64 after (BitVec.ofInt 64 slot) = Guards.load64 before (BitVec.ofInt 64 slot) := by
  have byte (i : Int) (lo : 0 ≤ i) (hi : i < 8) :
      after (BitVec.ofInt 64 slot + BitVec.ofInt 64 i) =
      before (BitVec.ofInt 64 slot + BitVec.ofInt 64 i) := by
    have bound : 0 ≤ slot + i ∧ slot + i < 2^64 := by omega
    simpa only [machineMemory, if_pos bound, BitVec.ofInt_add] using h i lo hi
  unfold Guards.load64
  have z := h 0 (by decide) (by decide)
  have bound : 0 ≤ slot ∧ slot < 2^64 := by omega
  simp only [machineMemory, Int.add_zero, if_pos bound] at z
  have h1 := byte 1 (by decide) (by decide)
  rw [show BitVec.ofInt 64 1 = 1 from by decide] at h1
  have h2 := byte 2 (by decide) (by decide)
  rw [show BitVec.ofInt 64 2 = 2 from by decide] at h2
  have h3 := byte 3 (by decide) (by decide)
  rw [show BitVec.ofInt 64 3 = 3 from by decide] at h3
  have h4 := byte 4 (by decide) (by decide)
  rw [show BitVec.ofInt 64 4 = 4 from by decide] at h4
  have h5 := byte 5 (by decide) (by decide)
  rw [show BitVec.ofInt 64 5 = 5 from by decide] at h5
  have h6 := byte 6 (by decide) (by decide)
  rw [show BitVec.ofInt 64 6 = 6 from by decide] at h6
  have h7 := byte 7 (by decide) (by decide)
  rw [show BitVec.ofInt 64 7 = 7 from by decide] at h7
  rw [h7,h6,h5,h4,h3,h2,h1,z]

theorem frame_address {g top : Int} {d : Nat} (inside : -(d : Int) ≤ g ∧ g+8 ≤ 0)
    (valid : 0 ≤ top-d ∧ top < 2^64) : 0 ≤ top+g ∧ top+g+8 ≤ 2^64 := by omega

theorem loan_preserves {g s n : Int} {d : Nat}
    (inside : -(d : Int) ≤ g) (disjoint : s+n ≤ g ∨ g+8 ≤ s)
    (top : Int) (before after : Memory)
    (effect : CompressorWrites before after (top-d) (top+s) n) :
    SameGuard before after (top+g) := by
  intro i lo hi
  apply effect <;> omega

def StoreWrites (before after : Memory) (dst width : Int) :=
  ∀ p, (p < dst ∨ dst+width ≤ p) → after p = before p

theorem store_preserves {g dst n : Int} (disjoint : dst+n ≤ g ∨ g+8 ≤ dst)
    (before after : Memory) (eff : StoreWrites before after dst n) : SameGuard before after g := by
  intro i lo hi
  apply eff
  omega

/-- X23 addresses the private block, AND X9,X8,#(2^k-1) bounds the byte index,
and STRB W10,[X23,X9] writes exactly one byte. -/
def indexedBlock (setup mask store d : Nat) : Option (Int × Nat) := do
  let base ← argOffset 23 setup d none
  guard (store == 0x38296aea && mask &&& 0xffff03ff == 0x92400109)
  let bitsSet := bits mask 10 6 + 1
  guard (bitsSet < 64)
  return (base, 2^bitsSet)

theorem indexed_preserves {g b : Int} {n : Nat} (pos : 0 < n)
    (separate : b+n ≤ g ∨ g+8 ≤ b) (top : Int) (cursor : BitVec 64) (before after : Memory)
    (eff : StoreWrites before after (top+b+(cursor.toNat % n : Nat)) 1) :
    SameGuard before after (top+g) := by
  have h := Nat.mod_lt cursor.toNat pos
  apply store_preserves _ before after eff
  omega

/-- Decode every context-destination store in the release update routines.
The incoming mutable context is retained in callee-saved X19. -/
def contextRange (w : Nat) : Option (Int × Int) :=
  if w &&& 0xffc003e0 == 0xad000260 then some (16 * signed (bits w 15 7) 7,32)
  else if w &&& 0xffe00fe0 == 0x3c800260 then some (signed (bits w 12 9) 9,16)
  else if w &&& 0xffc003e0 == 0xf9000260 then some (8 * bits w 10 12,8)
  else none

theorem context_preserves {g cap off n top ctx : Int} {d : Nat}
    (frame : -(d : Int) ≤ g ∧ g+8 ≤ 0) (within : 0 ≤ off ∧ off+n ≤ cap)
    (privateStack : ctx+cap ≤ top-d ∨ top ≤ ctx) (before after : Memory)
    (eff : StoreWrites before after (ctx+off) n) : SameGuard before after (top+g) := by
  apply store_preserves _ before after eff
  omega

/-- Scalar, SIMD and pair store addressing classes in the decoded update bodies.
The instruction-level update checker separately rejects unrecognized instructions. -/
def indirectStore (w : Nat) : Bool :=
  let base := bits w 5 5
  let op := bits w 22 2
  base != 29 && base != 31 &&
    ((w &&& 0x3a000000 == 0x28000000 && (op % 2) == 0) ||
     ((w &&& 0x3b000000 == 0x39000000 || w &&& 0x3b000000 == 0x38000000) &&
       (op == 0 || (op == 2 && bits w 26 1 == 1))))

end Norito.Release.GuardSha
