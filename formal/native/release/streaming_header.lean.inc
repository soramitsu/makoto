def defaultTarget (pc : Nat) (raw : Array Nat) : Option (Nat × Nat) := do
  guard (raw.size == 2)
  let m ← raw[0]?
  guard (m &&& 0xff80001f == 0x52800002)
  let b ← raw[1]?
  guard (b >>> 26 == 5)
  let dst ← target (pc+4) (b%2^26) 26
  return (dst, (bits m 5 16) <<< (16*bits m 21 2))

def wordSite (raw : Array Nat) (base idx offset : Nat) : Option Nat := do
  let call ← raw[idx]?
  guard (call >>> 26 == 37)
  let last ← raw[idx-1]?
  let k := if last == 0xaa0203f4 then idx-2 else idx-1 -- MOV x20,x2 saves maximum
  let mode ← raw[k]?
  guard (mode &&& 0xffe0001f == 0x52800001 && bits mode 5 16 == offset)
  guard (raw[k-1]? == some 0x910043e0) -- private descriptor SP+16
  target (base+4*idx) (call%2^26) 26

def maxBranch (r : Array Nat) (base cmpIndex : Nat) : Option (Nat × Nat) := do
  let cmp ← r[cmpIndex]?
  let b ← r[cmpIndex+1]?
  guard (cmp == 0xeb14001f && b &&& 0xff00001f == 0x54000009)
  let dest ← target (base+4*(cmpIndex+1)) (bits b 5 19) 19
  return (base+4*(cmpIndex+2),dest)

def admitsColumn (cond size maximum : Nat) : Bool :=
  if cond = 9 then size ≤ maximum else if cond = 3 then size < maximum else false

theorem inclusiveMaximum (size maximum : BitVec 64) :
    admitsColumn 9 size.toNat maximum.toNat = true ↔ size.toNat ≤ maximum.toNat := by
  simp [admitsColumn]

-- First LDP loads the slice pointer and count. SUBS sets C exactly when
-- cap >= field, and CCMP #7 with clear fallback flags admits the LDR W path
-- precisely when eight bytes remain. Fast path includes the helper's RET.
def fastReader (r : Array Nat) (pc : Nat) : Bool :=
  r.extract 0 3 == #[0xa9402408,0xeb01012a,0xfa472940] &&
  r[3]?.isSome && r[3]! &&& 0xff00001f == 0x54000008 &&
  target (pc+12) (bits r[3]! 5 19) 19 == some (pc+228) &&
  r.extract 57 69 == #[0x8b010108,0xb9400109,0x3940110a,0xaa0a8129,0x3940150a,0xaa0aa129,
                         0x3940190a,0xaa0ac12b,0x91001d08,0x39400108,0xaa08e160,0xd65f03c0]

theorem bothReadable (cap offset : Nat) (full : 40 ≤ cap ∧ cap < 2^64)
    (field : offset = 23 ∨ offset = 31) :
    7 < cap-offset ∧ offset+8 ≤ cap ∧ (∀ i < 8, offset+i < cap) := by
  rcases field with rfl|rfl <;> refine ⟨by omega,by omega,?_⟩ <;> intro i hi <;> omega

def lane (m : Nat → BitVec 8) (at_ i : Nat) : BitVec 64 :=
  (m (at_+i)).zeroExtend 64 <<< (i*8)

def wireWord (m : Nat → BitVec 8) (at_ : Nat) : Nat → BitVec 64
  | 0 => 0
  | n+1 => wireWord m at_ n ||| lane m at_ n

-- Darwin AArch64's unaligned little-endian LDR W supplies bytes 0..3
-- and zero-extends into X9. The four following byte loads fill bits 32..63.
def fastResult (m : Nat → BitVec 8) (at_ : Nat) : BitVec 64 :=
  let x9 := wireWord m at_ 4
  let x9 := x9 ||| lane m at_ 4
  let x9 := x9 ||| lane m at_ 5
  let x11 := x9 ||| lane m at_ 6
  x11 ||| lane m at_ 7

theorem littleEndianResult (m : Nat → BitVec 8) (at_ : Nat) :
    fastResult m at_ = wireWord m at_ 8 := rfl
