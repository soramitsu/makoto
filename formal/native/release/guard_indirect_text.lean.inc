namespace Norito.Release.TextGuard
open Norito.Release.FinalGuard Norito.Native.TextObject

-- Covering certifies each intermediate store, including the last store in
-- the last vector iteration. A later overwrite cannot hide an out-of-frame write.
theorem contained {ops : List (Nat × Nat)} {first last : Nat}
    (h : covering first ops = some last) :
    first ≤ last ∧ ∀ p ∈ ops, first ≤ p.1 ∧ p.1+p.2 ≤ last := by
  induction ops generalizing first with
  | nil => simp [covering] at h; subst first; simp
  | cons p ps ih =>
    rcases p with ⟨off,bytes⟩
    simp only [covering] at h
    split at h <;> rename_i eq
    · subst off
      obtain ⟨lastHi,inside⟩ := ih h
      constructor
      · omega
      · intro q mem
        rcases List.mem_cons.mp mem with same|rest
        · subst q; simp; omega
        · have := inside q rest; omega
    · contradiction

def shift (w : Window) (off : Int) (n : Nat) : Window := ⟨w.object,w.offset+off,n⟩

def signed9 (q : Nat) : Int := if q < 256 then q else (q : Int)-512

-- Exact suffix store instruction encodings. Only STR[B/H/S], STP X (offset),
-- and STUR X occur here. X19 starts at the alignment byte of the Text result.
def suffixStore (w d fp : Nat) (x19 : Window) : Option Window := do
  let rn := (w >>> 5)%32
  let base ← if rn == 19 then some x19
    else if rn == 29 then some ⟨.stack,-(fp : Int),0⟩
    else if rn == 31 then some ⟨.stack,-(d : Int),0⟩ else none
  let op := w &&& 0xffc00000
  if op == 0xa9000000 then
    let imm := (w >>> 15)%128
    return shift base (8*(if imm < 64 then (imm : Int) else (imm : Int)-128)) 16
  if w &&& 0xffe00c00 == 0xf8000000 then
    return shift base (signed9 ((w >>> 12)%512)) 8
  let n ← if op == 0x39000000 then some 1 else if op == 0x79000000 then some 2
    else if op == 0xbd000000 then some 4 else none
  return shift base (n*((w >>> 10)%4096) : Nat) n

-- All source bits of a native memcpy are read-only. The destination is its
-- full caller-visible write window, including the separately-owned result
-- in text::empty and the private caller slot in its closed fixture.
def loan (w : Window) (n : Nat) : Window := shift w 0 n
end Norito.Release.TextGuard
