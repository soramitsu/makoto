import CrcCopySlotModel

namespace Norito.Release.CrcCopy
open Norito.Native.Flow (bits)
open Norito.Release.CrcSlot

/-- Offsets in this block are relative to the common source and destination
    cursors at block entry. Each lane origin describes all sixteen bytes. -/
structure Origins where
  q : Array (Option Nat) := Array.replicate 32 none
  src : Nat := 0
  dst : Nat := 0
  writes : List (Nat × Nat × Nat) := []

def originStep (i w : Nat) (s : Origins) : Option Origins := do
  let op ← decode i w
  let hi := w &&& 0xffc00000
  let rd := bits w 0 5
  let rn := bits w 5 5
  let rt2 := bits w 10 5
  if [0x3dc00000,0x3cc00000,0xad400000].contains hi then
    guard (rn == 10)
    let pair := hi == 0xad400000
    let post := hi == 0x3cc00000
    let imm := if post then 0 else if pair then bits w 15 7 else bits w 10 12
    guard (!pair || imm < 64)
    let off := s.src+16*imm
    let q := s.q.set! rd (some off)
    return {s with q := if pair then q.set! rt2 (some (off+16)) else q,
                   src := if post then s.src+16 else s.src}
  if hi == 0x91000000 && rd == 10 && rn == 10 then
    return {s with src := s.src+bits w 10 12}
  match op with
  | .advance k => return {s with dst := s.dst+k}
  | .store p offset width post =>
    let off := s.dst+offset
    guard (s.q[rd]! == some off)
    if width == 32 then guard (s.q[rt2]! == some (off+16)) else guard (width == 16)
    return {s with dst := s.dst+post, writes := s.writes ++ [(p,off,width)]}
  | _ =>
    let a := w &&& 0xffe0fc00
    let u := w &&& 0xfffffc00
    if [0x0ee0e000,0x4ee0e000,0x6e201c00,0x2e201c00].contains a ||
        [0x9e670000,0x4e080c00].contains u || w == 0x4e180421 then
      return {s with q := s.q.set! rd none}
    return s

def origins (p : Nat) (s : Origins) : List Nat → Option Origins
  | [] => some s
  | w::ws => do origins (p+1) (← originStep p w s) ws

/-- At the split initializer a block may carry 112 bytes written before
    either pointer moves. Validate the entire interval already written plus
    all new contiguous transfers against both physical cursor advances. -/
def contiguous (k : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => some k
  | (_,off,width)::rest => if k == off then contiguous (k+width) rest else none

structure Transfer where
  advance : Nat
  writes : List (Nat × Nat × Nat)
  deriving DecidableEq, Inhabited

def transfer (pc : Nat) (raw : List Nat) : Option Transfer := do
  let s ← origins pc {} raw
  guard (s.src == s.dst)
  return ⟨s.dst,s.writes⟩

abbrev Mem := Int → BitVec 8

def outside (p start size : Int) : Prop := p < start ∨ start+size ≤ p

/-- Model a copy from the current shared memory. Every offset in an emitted
    vector store was checked against the defining load into its Q register. -/
def storeBytes (m : Mem) (src dst off width : Int) : Mem :=
  fun p => if dst+off ≤ p ∧ p < dst+off+width then m (src+(p-dst)) else m p

def writeAll (m : Mem) (src dst used : Int) : List (Nat × Nat × Nat) → Mem
  | [] => m
  | (_,off,width)::rest =>
    writeAll (storeBytes m src dst (used+off) width) src dst used rest

structure Good (orig m : Mem) (src dst n stack stackSize copied : Int) : Prop where
  source : ∀ i, 0 ≤ i → i < n → m (src+i) = orig (src+i)
  output : ∀ i, 0 ≤ i → i < copied → m (dst+i) = orig (src+i)
  other : ∀ p, outside p dst n → outside p stack stackSize → m p = orig p

theorem writeGood {orig m src dst n stack stackSize k off width}
    (good : Good orig m src dst n stack stackSize k) (apart : src+n ≤ dst ∨ dst+n ≤ src)
    (start : 0 ≤ off) (overlap : off ≤ k) (stop : off+width ≤ n) :
    Good orig (storeBytes m src dst off width) src dst n stack stackSize (max k (off+width)) := by
  constructor
  · intro i lo hi
    rw [storeBytes, if_neg (by omega)]
    exact good.source i lo hi
  · intro i lo hi
    by_cases hits : dst+off ≤ dst+i ∧ dst+i < dst+off+width
    · simp only [storeBytes,if_pos hits]
      rw [show dst+i-dst=i by omega]
      exact good.source i lo (by omega)
    · simp only [storeBytes,if_neg hits]
      apply good.output i lo
      omega
  · intro p out stk
    unfold outside at out
    rw [storeBytes, if_neg (by omega)]
    exact good.other p out stk

theorem weaken {orig m src dst n stack stackSize a b}
    (good : Good orig m src dst n stack stackSize a) (h : b ≤ a) :
    Good orig m src dst n stack stackSize b :=
  ⟨good.source, fun i lo hi => good.output i lo (by omega), good.other⟩

theorem grow {orig m src dst n stack stackSize used} {before after : Nat} {rows}
    (good : Good orig m src dst n stack stackSize (used+before))
    (apart : src+n ≤ dst ∨ dst+n ≤ src) (initial : 0 ≤ used)
    (adjacent : contiguous before rows = some after) (bound : used+after ≤ n) :
    Good orig (writeAll m src dst used rows) src dst n stack stackSize (used+after) := by
  induction rows generalizing m before with
  | nil => simp [contiguous] at adjacent; subst after; exact good
  | cons row rows ih =>
    obtain ⟨p,off,width⟩ := row
    simp only [contiguous] at adjacent
    split at adjacent <;> rename_i eq
    · have ident : before=off := eq_of_beq eq
      subst off
      have increasing (k : Nat) (rs : List (Nat × Nat × Nat)) (z : Nat)
          (valid : contiguous k rs = some z) : k ≤ z := by
        induction rs generalizing k with
        | nil => simp [contiguous] at valid; omega
        | cons row rs rh =>
          obtain ⟨pc,c,w⟩ := row
          simp only [contiguous] at valid
          split at valid
          · have := rh _ valid; omega
          · contradiction
      have cap := increasing _ _ _ adjacent
      have step := writeGood good apart (off := used+before) (width := width) (by omega) (by omega) (by omega)
      apply ih (before := before+width) (by apply weaken step; omega) adjacent
    · contradiction

theorem initial {m : Mem} {src dst n stack stackSize : Int} :
    Good m m src dst n stack stackSize 0 :=
  ⟨fun _ _ _ => rfl, fun i lo hi => by omega, fun _ _ _ => rfl⟩

/-- Some short routines copy overlapping head and tail machine words. A
    repeated write extends the copied prefix only by its previously unseen suffix. -/
def covered (k : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => some k
  | (_,off,w)::xs => if off ≤ k then covered (max k (off+w)) xs else none

private theorem coversMore {k end_ rows} (h : covered k rows = some end_) : k ≤ end_ := by
  induction rows generalizing k with
  | nil => simp [covered] at h; omega
  | cons row xs ih =>
    obtain ⟨p,off,w⟩ := row
    simp only [covered] at h
    split at h
    · have := ih h; omega
    · contradiction

theorem growCovered {orig m src dst n stack stackSize used} {before after : Nat} {rows}
    (good : Good orig m src dst n stack stackSize (used+before))
    (apart : src+n ≤ dst ∨ dst+n ≤ src) (initial : 0 ≤ used)
    (joined : covered before rows = some after) (bound : used+after ≤ n) :
    Good orig (writeAll m src dst used rows) src dst n stack stackSize (used+after) := by
  induction rows generalizing m before with
  | nil => simp [covered] at joined; subst after; exact good
  | cons row xs ih =>
    obtain ⟨p,off,w⟩ := row
    simp only [covered] at joined
    split at joined <;> rename_i preceding
    · have len := coversMore joined
      have step := writeGood good apart (off := used+off) (width := w) (by omega) (by omega) (by omega)
      apply ih (before := max before (off+w)) (weaken step (by omega)) joined
    · contradiction

end Norito.Release.CrcCopy
