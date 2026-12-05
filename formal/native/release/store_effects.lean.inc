import LinkSlotMemory

namespace Norito.Release.StoreEffects
open Norito.Native.Flow Norito.Release.LinkSlotMemory

abbrev W := BitVec 64
inductive Offset where
  | imm (bytes : Int)
  | reg (rm extend scale : Nat)
  deriving DecidableEq, Repr

structure Store where
  base : Nat
  offset : Offset
  writeback : Option Int
  simd : Bool
  rt : Nat
  second : Option Nat
  width : Nat -- Total bytes, including both registers of a pair.
  deriving DecidableEq, Repr

/-- The outer option records decoding success. The inner option selects a store. -/
def decode (w : Nat) : Option (Option Store) := do
  let shape ← decodeWrite w
  let pair := w &&& 0x3a000000 == 0x28000000
  let simd := bits w 26 1 == 1
  let rt := bits w 0 5
  let rt2 := if pair then some (bits w 10 5) else none
  match shape with
  | .none => return none
  | .indexed rn rm width =>
    let scale := if bits w 12 1 == 1 then width else 1
    return some ⟨rn,.reg rm (bits w 13 3) scale,none,simd,rt,none,width⟩
  | .immediate rn off width =>
    let wb := if pair && bits w 23 1 == 1 then
      some (signed (bits w 15 7) 7 * (width/2 : Nat))
    else if !pair && w &&& 0x3b200400 == 0x38000400 then some (signed (bits w 12 9) 9)
    else none
    return some ⟨rn,.imm off,wb,simd,rt,rt2,width⟩

def gpr (regs : Nat → W) (r : Nat) : W := if r = 31 then 0 else regs r

def baseValue (s : Store) (regs : Nat → W) (sp : W) :=
  if s.base = 31 then sp else regs s.base

def address (s : Store) (regs : Nat → W) (sp : W) : W :=
  baseValue s regs sp + match s.offset with
  | .imm bytes => BitVec.ofInt 64 bytes
  | .reg rm extend scale =>
    let v := gpr regs rm
    let i := if extend = 2 then (v.setWidth 32).setWidth 64
             else if extend = 6 then (v.setWidth 32).signExtend 64 else v
    i * BitVec.ofNat 64 scale

def updatedBase (s : Store) (regs : Nat → W) (sp : W) : Option W :=
  s.writeback.map fun k => baseValue s regs sp + BitVec.ofInt 64 k

def intWrites (s : Store) (regs : Nat → W) (sp : W) : List (Nat × W) :=
  if s.base = 31 then [] else (updatedBase s regs sp).toList.map fun v => (s.base,v)

/-- The first byte is the low byte of Rt. A paired store continues with Rt2. -/
def byte (s : Store) (regs : Nat → W) (vec : Nat → BitVec 128) (i : Nat) : BitVec 8 :=
  let (r,k) := match s.second with
    | none => (s.rt,i)
    | some rt2 => if i < s.width/2 then (s.rt,i) else (rt2,i-s.width/2)
  let word := if s.simd then vec r else (gpr regs r).setWidth 128
  (word >>> (8*k)).setWidth 8

def execute (s : Store) (regs : Nat → W) (vec : Nat → BitVec 128) (sp : W) (m : Guards.Memory) : Guards.Memory :=
  fun p =>
    let i := (p-address s regs sp).toNat
    if i < s.width then byte s regs vec i else m p

theorem outside {s : Store} {regs vec sp m} (p : W)
    (nowrap : (address s regs sp).toNat + s.width ≤ 2^64)
    (miss : p.toNat < (address s regs sp).toNat ∨ (address s regs sp).toNat+s.width ≤ p.toNat) :
    execute s regs vec sp m p = m p := by
  unfold execute
  apply if_neg
  by_cases le : address s regs sp ≤ p
  · rw [BitVec.toNat_sub_of_le le]; change (address s regs sp).toNat ≤ p.toNat at le; omega
  · have lt : p < address s regs sp := by
      change ¬ (address s regs sp).toNat ≤ p.toNat at le
      change p.toNat < (address s regs sp).toNat
      omega
    rw [BitVec.toNat_sub_of_lt lt]; omega

theorem inside {s : Store} {regs vec sp m i} (width : s.width ≤ 2^64) (within : i < s.width) :
    execute s regs vec sp m (address s regs sp + BitVec.ofNat 64 i) = byte s regs vec i := by
  unfold execute
  have exactIndex : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have cancel : address s regs sp + BitVec.ofNat 64 i - address s regs sp = BitVec.ofNat 64 i := by bv_omega
  rw [cancel,exactIndex,if_pos within]
end Norito.Release.StoreEffects
