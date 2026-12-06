import Lean
import StoreWriteback
import PhysicalCalls
import PhysicalReturns
import WritebackImage

namespace Norito.Release.LinkedStoreStep
open Norito.Native.Flow Norito.Release.LinkRegister Norito.Release.CallFrames
open Norito.Release.LinkCandidate (env)
open Norito.Release.PhysicalCalls (inImage)
open Norito.Release.RegisterWrites Norito.Release.PhysicalReturns

/-- Given an actual fetched store, the machine word supplies both its integer writes and
    its stack writeback. The footprint for a live spill concerns data memory alone. -/
theorem observed {a : Entry env} {s : State} {op : StoreEffects.Store} {top : Nat}
    (own : inImage a) (valid : 8 ≤ top ∧ top ≤ 2^64) (fetch : (pc,w) ∈ a.f.code)
    (dec : decode w (a.f.depth pc) = some .keep) (store : StoreEffects.decode w = some (some op))
    (sp : W) (flow : eval env a.f.start a.f.finish w ⟨pc,a.f.depth pc⟩ = some es) (edge : e ∈ es)
    (vec : Nat → BitVec 128) (bytes : (a.marks pc).slot = true → ∀ p : Nat, top-8 ≤ p → p < top →
        StoreEffects.execute op s.reg vec sp s.mem (BitVec.ofNat 64 p) = s.mem (BitVec.ofNat 64 p)) :
    stackEffect w = some (StoreWriteback.stackDelta op) ∧
    Observed a (top : Int) ⟨pc,a.f.depth pc⟩ s e
      ⟨applyWrites s.reg (StoreEffects.intWrites op s.reg sp),StoreEffects.execute op s.reg vec sp s.mem⟩ := by
  obtain ⟨delta,ds,dest,allowed⟩ := StoreWriteback.effects (WritebackImage.atStore own fetch) store s.reg sp
  exact ⟨delta,.ordinary fetch dec dest _ allowed flow edge (fun live => natFootprint valid (bytes live))⟩

/-- A classified SP/FP store uses the incoming SP and recorded frame offset.
    Its upper bound follows from the decoded instruction and the static stack check. -/
theorem directBytes {w depth base width : Nat} {off : Int} {fp owns : Bool} {op : StoreEffects.Store}
    (shape : LinkSlotMemory.decodeWrite w = some (.immediate base off width))
    (store : StoreEffects.decode w = some (some op))
    (kind : LinkSlotMemory.classify owns fp w depth = some .stackStore)
    (entrySP top : Nat) (mapped : top ≤ 2^64 ∧ 0 ≤ (entrySP : Int) + LinkSlotMemory.frameOffset base depth off)
    (privateFrame : (entrySP : Int) + LinkSlotMemory.limit owns ≤ (top : Int)-8)
    (regs : Nat → W) (vec : Nat → BitVec 128) (mem : Guards.Memory) (sp : W)
    (stack : sp = BitVec.ofInt 64 ((entrySP : Int)-depth))
    (frame : base = 29 → regs 29 = BitVec.ofInt 64 ((entrySP : Int)-16))
    (p : Nat) (lo : top-8 ≤ p) (hi : p < top) :
    StoreEffects.execute op regs vec sp mem (BitVec.ofNat 64 p) = mem (BitVec.ofNat 64 p) := by
  have fixed : base = 31 ∨ base = 29 := by
    by_cases n31 : base = 31
    · exact Or.inl n31
    · by_cases n29 : base = 29
      · exact Or.inr n29
      · simp [LinkSlotMemory.classify,shape,n31,n29] at kind
  have bound := LinkSlotMemory.privateStop shape kind
  have data : op.base = base ∧ op.offset = .imm off ∧ op.width = width := by
    simp [StoreEffects.decode,shape] at store
    subst op
    exact ⟨rfl,rfl,rfl⟩
  have addr : StoreEffects.address op regs sp = BitVec.ofInt 64
      ((entrySP : Int)+LinkSlotMemory.frameOffset base depth off) := by
    rcases fixed with h | h
    · subst base
      simp [StoreEffects.address,StoreEffects.baseValue,data,stack,LinkSlotMemory.frameOffset,←BitVec.ofInt_add]
      congr 1 <;> omega
    · subst base
      simp [StoreEffects.address,StoreEffects.baseValue,data,frame,LinkSlotMemory.frameOffset,←BitVec.ofInt_add]
      congr 1 <;> omega
  have range : ((StoreEffects.address op regs sp).toNat : Int) =
      (entrySP : Int) + LinkSlotMemory.frameOffset base depth off := by
    rw [addr,BitVec.toNat_ofInt,Int.emod_eq_of_lt mapped.2 (by omega)]
    exact Int.toNat_of_nonneg mapped.2
  have natP : (BitVec.ofNat 64 p).toNat = p := Nat.mod_eq_of_lt (by omega)
  apply StoreEffects.outside
  · rw [data.2.2]; omega
  · rw [natP,data.2.2]; omega

open Lean in
run_cmd do
  for th in [``observed, ``directBytes] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.LinkedStoreStep
