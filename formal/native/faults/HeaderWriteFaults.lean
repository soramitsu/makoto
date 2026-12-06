import FieldWindows

namespace Norito.Native.Diagnostics.HeaderWriteFaults

/-- Decode all 152 ordinary header instructions. Six early bounds blocks follow the
    three loop diagnostics in the image, and are separately linked by headerGuards. -/
def certificate (code : Array Nat) (base writer bzero schemaIn schemaOut padFault byte22 byte39 : Nat) :=
  code.size == 152 && FieldWindows.matchRule code base (0,[
    0xd10103ff,0xa90157f6,0xa9024ff4,0xa9037bfd,0x9100c3fd,0x3dc00000,0x3d8003e0,0xf94007f5,
    .cb 0xb4000015 182,0xa9402428,0xf94003f6,0x528009ca,0x390002ca,0xf10006bf,.cond 0 192,0x52800a4a,
    0x390006ca,0xf1000abf,.cond 9 202,0x52800a8a,0x39000aca,0xf1000ebf,.cond 0 212,0x5280060a,
    0x39000eca,0xf10012bf,.cond 9 222,0x390012df,0xf10016bf,.cond 0 232,0xaa0303f3,0xaa0203f4,
    0x71000a9f,0x1a9f17ea,0x390016ca,0xd1005aaa,0xb100455f,.cond 8 50,0xf100413f,.cond 3 50,
    0x91001aca,0xeb08015f,.cond 0 90,0xcb0a010b,0xeb08014c,0x9a8b818b,0xf1003d7f,.cond 8 64,
    0xeb08015f,.cond 9 64,0xd1001aaa,0xeb0a013f,0x9a8a312b,0x528001ea,0xf1003d7f,0x9a8a316a,
    0xf100217f,.cond 3 62,0xcb0802cb,0x9100196b,0xf100217f,.cond 2 67,0xd280000a,.b 79,
    0x3dc00100,0x3d800140,.b 90,0x9100054a,0xf240094b,0x5280010c,0x9a8b018b,0xcb0b014a,
    0x91001acb,0xaa0803ec,0xaa0a03ed,0xfc408580,0xfc008560,0xf10021ad,.cond 1 75,0x91001acb,
    0x9100194c,0xeb15019f,.cond 2 schemaOut,0xeb0a013f,.cond 0 schemaIn,0x386a690c,0x382a696c,0x9100054a,
    0xf100415f,.cond 1 80,0xf1005abf,.cond 9 byte22,0x39005adf,0x910003e0,0x528002e1,0xaa0403e2,
    .bl writer,0xf1009ebf,.cond 9 byte39,0x52800048,0x7100069f,0x1a9f0108,0x39009ec8,0xf100a67f,
    .cond 3 116,0xeb15027f,.cond 8 116,0xd100a261,0x9100a2c0,.bl bzero,0x52800000,0xa9437bfd,
    0xa9424ff4,0xa94157f6,0x910103ff,0xd65f03c0,0xf100a668,.cond 3 146,0xd100a2a9,0xeb08013f,
    0x9a883128,0xf101011f,.cond 2 125,0x52800508,.b 138,0x91000508,0xf2401509,0x5280080a,
    0x9a890149,0xcb090109,0x9100a128,0x910162ca,0x6f00e400,0xad3e8140,0xad3f8140,0x9101014a,
    0xf1010129,.cond 1 133,0xcb0802a9,0x8b0802ca,0xcb080268,.cb 0xb4000009 padFault,0x3800155f,0xd1000529,
    0xf1000508,.cond 1 141,0x52800000,0xa9437bfd,0xa9424ff4,0xa94157f6,0x910103ff,0xd65f03c0])

inductive Exit | prefix | schemaIn | schemaOut | byte22 | word23 | byte39 | padding | ok deriving DecidableEq

/-- Number of bytes skipped by the eight- or 64-byte copy/clear prefix. The scalar
    tail always handles the last group, including an exactly aligned remainder. -/
def vectorSkip (enabled : Bool) (stride m : Nat) :=
  if enabled && stride ≤ m then
    let r := (m+1)%stride
    m+1-(if r=0 then stride else r)
  else 0

theorem skipBound (enabled : Bool) (stride m : Nat) (positive : 0 < stride) :
    vectorSkip enabled stride m ≤ m := by
  unfold vectorSkip
  split <;> try omega
  dsimp only
  split <;> omega

def schemaTail (out input : Nat) : Nat → Nat → Option Exit
  | _, 0 => none
  | i, n+1 =>
    if out ≤ i+6 then some .schemaOut
    else if input = i then some .schemaIn
    else schemaTail out input (i+1) n

def sourceSchema (out input end_ : Nat) :=
  if out-6 < end_ ∧ out-6 ≤ input then some Exit.schemaOut
  else if input < end_ then some .schemaIn else none

theorem schemaTailSpec (out input i n : Nat) (o : 6+i ≤ out) (s : i ≤ input) :
    schemaTail out input i n = sourceSchema out input (i+n) := by
  induction n generalizing i with
  | zero => simp only [schemaTail,sourceSchema,Nat.add_zero,if_neg (show ¬(out-6 < i ∧ out-6 ≤ input) by omega), if_neg (show ¬ input < i by omega)]
  | succ n ih =>
    rw [schemaTail]
    by_cases stop : out ≤ i+6
    · rw [if_pos stop]
      simp only [sourceSchema, if_pos (show out-6 < i+(n+1) ∧ out-6 ≤ input by omega)]
    · rw [if_neg stop]
      by_cases empty : input = i
      · rw [if_pos empty]
        simp only [sourceSchema,if_neg (show ¬(out-6 < i+(n+1) ∧ out-6 ≤ input) by omega),
          if_pos (show input < i+(n+1) by omega)]
      · rw [if_neg empty,ih (i+1) (by omega) (by omega)]
        rw [show i+1+n = i+(n+1) by omega]

def schema (out input : Nat) (fast vector : Bool) :=
  if fast then none
  else
    let k := vectorSkip vector 8 (min 15 (min input (out-6)))
    schemaTail out input k (16-k)

theorem schemaSpec (out input : Nat) (fast vector : Bool) (p : 6 ≤ out) (eligible : fast = true → 22 ≤ out ∧ 16 ≤ input) :
    schema out input fast vector = sourceSchema out input 16 := by
  unfold schema
  split
  · rename_i good
    have ⟨_,_⟩ := eligible good
    simp [sourceSchema,show ¬out-6 < 16 by omega,show ¬input < 16 by omega]
  · dsimp only
    generalize eq : vectorSkip vector 8 (min 15 (min input (out-6))) = k
    have b := skipBound vector 8 (min 15 (min input (out-6))) (by decide)
    rw [eq] at b
    rw [schemaTailSpec _ _ _ _ (by omega) (by omega),show k+(16-k)=16 by omega]

def padTail (available : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if available = 0 then true else padTail (available-1) n

theorem padTailSpec (avail n : Nat) : padTail avail n = decide (avail < n) := by
  induction n generalizing avail with
  | zero => simp [padTail]
  | succ n ih =>
    rw [padTail]
    split
    · rename_i zero; simp [zero]
    · rw [ih]; apply decide_eq_decide.mpr; omega

def pad (len stop : Nat) (vector : Bool) :=
  if stop < 41 ∨ stop ≤ len then false
  else
    let k := vectorSkip vector 64 (min (len-40) (stop-41))
    padTail (len-(40+k)) (stop-(40+k))

theorem padSpec (len stop : Nat) (vector : Bool) (header : 40 ≤ len) :
    pad len stop vector = decide (len < stop) := by
  unfold pad
  split
  · rename_i early; rw [decide_eq_false (by omega)]
  · dsimp only
    have b := skipBound vector 64 (min (len-40) (stop-41)) (by decide)
    rw [padTailSpec]
    apply decide_eq_decide.mpr
    omega


/-- In the copy dispatch CMN(len-22,17) sets C and clears Z exactly when a header of
    six or more bytes has fewer than sixteen output bytes left for the schema. -/
abbrev shortCopy (len : Word) :=
  2^64 ≤ (len-22).toNat + 17 ∧ ((len-22).toNat + 17)%2^64 ≠ 0

theorem shortCopySpec (len : Word) (active : 6 ≤ len.toNat) :
    shortCopy len ↔ len.toNat < 22 := by
  unfold shortCopy
  rw [BitVec.toNat_sub]
  change (2^64 ≤ ((2^64-22) + len.toNat)%2^64 + 17 ∧
    (((2^64-22)+len.toNat)%2^64 + 17)%2^64 ≠ 0) ↔ _
  have hi := len.isLt
  omega

theorem joinedWord (len : Nat) : frameWordRefuses true 23 len = decide (len < 31) := by
  unfold frameWordRefuses
  split
  · rename_i good
    rw [decide_eq_false (by omega)]
  · simp only [if_true]
    apply decide_eq_decide.mpr
    simp only [List.mem_cons]
    omega

def machine (len input start : Word) (direct schemaVector padVector : Bool) : Exit :=
  if len < 6 then .prefix
  else match schema len.toNat input.toNat (direct && !(decide (shortCopy len)) && decide (16 ≤ input.toNat)) schemaVector with
    | some e => e
    | none => if len ≤ 22 then .byte22 else if frameWordRefuses true 23 len.toNat then .word23
              else if len ≤ 39 then .byte39 else if pad len.toNat start.toNat padVector then .padding else .ok

def source (len input start : Nat) : Exit :=
  if len < 6 then .prefix
  else match sourceSchema len input 16 with
    | some e => e
    | none => if len ≤ 22 then .byte22 else if len < 31 then .word23
              else if len ≤ 39 then .byte39 else if len < start then .padding else .ok

theorem machineSource (len input start : Word) (direct sv pv : Bool) :
    machine len input start direct sv pv = source len.toNat input.toNat start.toNat := by
  unfold machine source
  change (if len.toNat < 6 then _ else _) = _
  by_cases small : len.toNat < 6
  · rw [if_pos small,if_pos small]
  · have eligible : (direct && !(decide (shortCopy len)) && decide (16 ≤ input.toNat)) = true →
          22 ≤ len.toNat ∧ 16 ≤ input.toNat := by
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      intro ⟨⟨_,hi⟩,lo⟩
      rw [shortCopySpec len (by omega)] at hi
      exact ⟨by omega,lo⟩
    rw [if_neg small,if_neg small,schemaSpec _ _ _ _ (by omega) eligible]
    cases src : sourceSchema len.toNat input.toNat 16 with
    | some e => rfl
    | none =>
      rw [joinedWord]
      change (if len.toNat ≤ 22 then _ else if decide (len.toNat < 31) then _ else if len.toNat ≤ 39 then _ else _) = _
      by_cases a : len.toNat ≤ 22
      · rw [if_pos a,if_pos a]
      · rw [if_neg a,if_neg a]
        simp only [decide_eq_true_eq]
        by_cases b : len.toNat < 31
        · rw [if_pos b,if_pos b]
        · rw [if_neg b,if_neg b]
          by_cases c : len.toNat ≤ 39
          · rw [if_pos c,if_pos c]
          · rw [if_neg c,if_neg c,padSpec _ _ _ (by omega)]
            simp only [decide_eq_true_eq]

end Norito.Native.Diagnostics.HeaderWriteFaults
