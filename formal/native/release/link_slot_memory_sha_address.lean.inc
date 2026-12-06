import ShaSlot

namespace Norito.Release.ShaSlot
open Norito.Release.StoreEffects

/-- Representation of an exact abstract value by a physical 64-bit register.
    Unknown values permit arbitrary incoming data, message words, or scratch. -/
def represents (stack state : Int) (v : Value) (raw : W) : Prop :=
  match v with
  | .unknown => True
  | .number n => raw = BitVec.ofNat 64 n
  | .stack i => raw = BitVec.ofInt 64 (stack+i)
  | .state i => raw = BitVec.ofInt 64 (state+i)

theorem adds {stack state v raw} (h : represents stack state v raw) (k : Int) :
    represents stack state (add v k) (raw + BitVec.ofInt 64 k) := by
  cases v with
  | unknown => trivial
  | number n =>
    change raw = BitVec.ofNat 64 n at h
    subst raw
    change _ = BitVec.ofNat 64 _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofInt]
    omega
  | stack i =>
    change raw = BitVec.ofInt 64 (stack+i) at h
    change _ = BitVec.ofInt 64 (stack+(i+k))
    rw [h,← BitVec.ofInt_add,Int.add_assoc]
  | state i =>
    change raw = BitVec.ofInt 64 (state+i) at h
    change _ = BitVec.ofInt 64 (state+(i+k))
    rw [h,← BitVec.ofInt_add,Int.add_assoc]

def representsRegs (stack state : Int) (r : Array Value) (actual : Nat → W) :=
  ∀ i, represents stack state r[i]! (actual i)

theorem locationWord {stack state regs} (s : Store) (gpr : Nat → W) (sp : W)
    (live : representsRegs stack state regs (fun r => if r = 31 then sp else gpr r))
    :
    represents stack state (location s regs) (address s gpr sp) := by
  have base := live s.base
  cases off : s.offset with
  | imm k =>
    simpa only [address,location,off,baseValue] using adds base k
  | reg rm ext scale =>
    by_cases x : ext = 3 <;> by_cases unit : scale = 1
    all_goals try (simp [location,off,x,unit,represents]; done)
    subst ext; subst scale
    by_cases zero : rm = 31
    · simpa [address,location,baseValue,StoreEffects.gpr,off,zero] using adds base 0
    cases known : regs[rm]! with
    | number n =>
      have exactIndex := live rm
      simp [known,represents,zero] at exactIndex
      simpa [address,location,baseValue,StoreEffects.gpr,off,known,zero,exactIndex] using adds base (n : Int)
    | unknown | stack | state => simp [location,off,known,zero,represents]

/-- Resolve the physical byte address from the abstract registers and ABI mappings.
    The private stack must be mapped down to the accessed offset. No hypothesis gives
    the instruction address or preservation of a spill byte. -/
theorem physicalSaved {len regs s} (safe : fits len regs s = true)
    (state stack top : Nat) (stackBelow : stack ≤ top-8) (stackMapped : stack ≤ 2^64)
    (stateMapped : state+len ≤ 2^64) (separate : state+len ≤ top-8 ∨ top ≤ state)
    (privateMapped : frameBytes len ≤ stack)
    (actual : Nat → W) (vec : Nat → BitVec 128) (sp : W) (mem : Guards.Memory)
    (live : representsRegs stack state regs (fun r => if r = 31 then sp else actual r))
    (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) :
    execute s actual vec sp mem p = mem p := by
  by_cases empty : s.width = 0
  · simp [execute,empty]
  have word := locationWord s actual sp live
  have asInt (u : Int) (low : 0 ≤ u) (high : u < 2^64) :
      ((BitVec.ofInt 64 u).toNat : Int) = u := by
    rw [BitVec.toNat_ofInt]
    change ((u % (2^64 : Int)).toNat : Int) = u
    rw [Int.emod_eq_of_lt low high,Int.toNat_of_nonneg low]
  cases whereAt : location s regs with
  | unknown | number => simp [fits,whereAt] at safe
  | stack k =>
    simp [fits,whereAt] at safe
    have bounds : -(frameBytes len : Int) ≤ k ∧ k+s.width ≤ 0 := by
      split at safe <;> simp_all
    have low : 0 ≤ (stack : Int)+k := by omega
    have high : (stack : Int)+k < 2^64 := by omega
    have phys := asInt ((stack : Int)+k) low high
    simp only [whereAt,represents] at word
    rw [←word] at phys
    apply outside <;> omega
  | state k =>
    simp [fits,whereAt] at safe
    have low : 0 ≤ (state : Int)+k := by omega
    have high : (state : Int)+k < 2^64 := by omega
    have phys := asInt ((state : Int)+k) low high
    simp only [whereAt,represents] at word
    rw [←word] at phys
    apply outside <;> omega
end Norito.Release.ShaSlot
