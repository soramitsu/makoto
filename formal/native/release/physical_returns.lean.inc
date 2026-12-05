import PhysicalCalls
import PairImage
import StoreEffects
import GuardShaModel

namespace Norito.Release.PhysicalReturns
open Norito.Native.Flow Norito.Release.LinkRegister Norito.Release.CallFrames
open Norito.Release.LinkCandidate (env)
open Norito.Release.PhysicalCalls (inImage)
open Norito.Release.RegisterWrites

abbrev Bytes (top : Int) (m n : Guards.Memory) :=
  LinkSlotMemory.savedBytes (GuardSha.machineMemory m) (GuardSha.machineMemory n) top

theorem wordKept (valid : 8 ≤ top ∧ top ≤ 2^64) (same : Bytes top m n) :
    Guards.load64 n (BitVec.ofInt 64 top - 8) = Guards.load64 m (BitVec.ofInt 64 top - 8) := by
  have h : GuardSha.SameGuard (GuardSha.machineMemory m) (GuardSha.machineMemory n) (top-8) := by
    intro i lo hi
    exact same _ (by omega) (by omega)
  have enough : 0 ≤ top-8 ∧ top-8+8 ≤ 2^64 := by omega
  simpa only [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg,
    show BitVec.ofInt 64 8 = 8 from rfl] using
    GuardSha.savedWord_unchanged enough h

/-- Adapt a footprint from a proof over natural byte addresses. -/
theorem natFootprint {top : Nat} (valid : 8 ≤ top ∧ top ≤ 2^64)
    (bytes : ∀ p : Nat, top-8 ≤ p → p < top →
      n (BitVec.ofNat 64 p) = m (BitVec.ofNat 64 p)) : Bytes (top : Int) m n := by
  intro i lo hi
  have inside : 0 ≤ i ∧ i < 2^64 := by omega
  simp only [GuardSha.machineMemory,if_pos inside]
  have addr : BitVec.ofInt 64 i = BitVec.ofNat 64 i.toNat := by
    conv => lhs; rw [← Int.toNat_of_nonneg inside.1]
    exact BitVec.ofInt_natCast _ _
  rw [addr]
  apply bytes <;> omega

/-- Adapt the unsigned machine-address windows used by the bounded-header proof. -/
theorem wordFootprint {top : W} (valid : 8 ≤ top.toNat)
    (bytes : ∀ p : W, top-8 ≤ p → p < top → n p = m p) : Bytes (top.toNat : Int) m n := by
  have bound := top.isLt
  apply natFootprint ⟨valid,by omega⟩
  intro p lo hi
  have inside : p < 2^64 := by omega
  have pNat : (BitVec.ofNat 64 p).toNat = p := Nat.mod_eq_of_lt inside
  have e : (8 : W) ≤ top := valid
  have start : (top-8).toNat = top.toNat-8 := BitVec.toNat_sub_of_le e
  apply bytes
  · change (top-8).toNat ≤ (BitVec.ofNat 64 p).toNat
    rwa [start,pNat]
  · change (BitVec.ofNat 64 p).toNat < top.toNat
    rwa [pNat]

structure State where
  reg : Nat → W
  mem : Guards.Memory

def pairState (s : State) : LinkPair.Machine := ⟨s.reg 30,s.reg 29,s.mem⟩
def view (top : Int) (s : State) := LinkPair.project (BitVec.ofInt 64 top) (pairState s)

def afterPair (pair : LinkPair.Site) (top : Int) (s : State) : State :=
  let t := LinkPair.execute pair (BitVec.ofInt 64 top) (pairState s)
  ⟨fun n => if n = 30 then t.lr else if n = 29 then t.fp else s.reg n,t.mem⟩

/-- The three observations refer to machine byte memory and permitted register writes.
    Only stores and ABI calls that can reach a live spill need its byte-footprint evidence. -/
inductive Observed (a : Entry env) (top : Int) : Point → State → Event → State → Prop where
  | ordinary (fetch : (pc,w) ∈ a.f.code) (dec : decode w (a.f.depth pc) = some .keep)
      (dest : destinations w = some outputs) (writes : List (Nat × W))
      (allowed : ∀ pair ∈ writes, pair.1 ∈ outputs)
      (flow : eval env a.f.start a.f.finish w ⟨pc,a.f.depth pc⟩ = some es) (edge : e ∈ es)
      (bytes : (a.marks pc).slot = true → Bytes top s.mem nextMem) :
      Observed a top ⟨pc,a.f.depth pc⟩ s e ⟨applyWrites s.reg writes,nextMem⟩
  | pair (member : op ∈ PairImage.sites) (fetch : (op.pc,op.word) ∈ a.f.code)
      (flow : eval env a.f.start a.f.finish op.word ⟨op.pc,op.depth⟩ = some es) (edge : e ∈ es) :
      Observed a top ⟨op.pc,op.depth⟩ s e (afterPair op top s)
  | call (fetch : (pc,w) ∈ a.f.code) (dec : decode w d = some .call)
      (flow : eval env a.f.start a.f.finish w ⟨pc,d⟩ = some es) (edge : e ∈ es)
      (bytes : (a.marks pc).slot = true → Bytes top s.mem t.mem) :
      Observed a top ⟨pc,d⟩ s e t

/-- An ordinary instruction whose decoder returns no store preserves data memory. -/
theorem readOnly {a : Entry env} {s : State}
    (fetch : (pc,w) ∈ a.f.code) (dec : decode w (a.f.depth pc) = some .keep)
    (_ : StoreEffects.decode w = some none) (dest : destinations w = some outputs)
    (allowed : ∀ pair ∈ writes, pair.1 ∈ outputs)
    (flow : eval env a.f.start a.f.finish w ⟨pc,a.f.depth pc⟩ = some es) (edge : e ∈ es) :
    Observed a top ⟨pc,a.f.depth pc⟩ s e ⟨applyWrites s.reg writes,s.mem⟩ :=
  .ordinary fetch dec dest writes allowed flow edge (by intro _ _ _ _; rfl)

/-- Execute the decoded store on the previous bytes and apply integer base writeback. The
    active byte window fits in a nonwrapping loan that is separate from the live spill. -/
theorem storeStep {a : Entry env} {s : State} {op : StoreEffects.Store} {top : Nat}
    (valid : 8 ≤ top ∧ top ≤ 2^64) (fetch : (pc,w) ∈ a.f.code)
    (dec : decode w (a.f.depth pc) = some .keep) (_ : StoreEffects.decode w = some (some op))
    (dest : destinations w = some outputs) (sp : W)
    (_stack : a.f.depth pc ≤ top ∧ sp = BitVec.ofNat 64 (top-a.f.depth pc))
    (allowed : ∀ pair ∈ StoreEffects.intWrites op s.reg sp, pair.1 ∈ outputs)
    (flow : eval env a.f.start a.f.finish w ⟨pc,a.f.depth pc⟩ = some es) (edge : e ∈ es)
    (vec : Nat → BitVec 128) (ptr : W) (extent : Nat)
    (loan : (a.marks pc).slot = true →
      ptr.toNat ≤ (StoreEffects.address op s.reg sp).toNat ∧
      (StoreEffects.address op s.reg sp).toNat+op.width ≤ ptr.toNat+extent ∧
      ptr.toNat+extent ≤ 2^64 ∧ (ptr.toNat+extent ≤ top-8 ∨ top ≤ ptr.toNat)) :
    Observed a top ⟨pc,a.f.depth pc⟩ s e ⟨applyWrites s.reg (StoreEffects.intWrites op s.reg sp),
      StoreEffects.execute op s.reg vec sp s.mem⟩ := by
  apply Observed.ordinary fetch dec dest _ allowed flow edge
  intro live
  obtain ⟨base,room,size,disjoint⟩ := loan live
  apply natFootprint valid
  intro j lo hi
  have machine : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  apply StoreEffects.outside
  · omega
  · rw [machine]; omega

theorem projects (own : inImage a) (valid : 8 ≤ top ∧ top ≤ 2^64) (h : Observed a top q s e t) :
    Transition env a.f a.marks q (view top s) e (view top t) := by
  cases h with
  | ordinary fetch dec dest writes allowed flow edge bytes =>
    exact PhysicalCalls.linkedOrdinaryStep own fetch dec dest writes _ allowed flow edge
      (fun live => wordKept valid (bytes live))
  | pair member fetch flow edge =>
    apply PairImage.everyPair member fetch flow edge
  | call fetch dec flow edge bytes =>
    exact .exec (afterCall := t.reg 30) fetch dec flow edge rfl (fun live => wordKept valid (bytes live))

inductive NativeRun (a : Entry env) (top : Int) (lr : W) : Point → State → Prop where
  | start (initial : s.reg 30 = lr) : NativeRun a top lr ⟨a.f.start,0⟩ s
  | more (before : NativeRun a top lr p s) (step : Observed a top p s (.localStep q) t) :
      NativeRun a top lr q t

theorem localRun (own : inImage a) (valid : 8 ≤ top ∧ top ≤ 2^64) (r : NativeRun a top lr p s) :
    Run env a.f a.marks lr p (view top s) := by
  induction r with
  | start initial =>
    rw [← initial]
    exact .start
  | more _ step ih => exact .more ih (projects own valid step)

inductive NativeReturn (top : Int) : Entry env → W → W → Prop where
  | ret (own : inImage a) (run : NativeRun a top lr p s) (step : Observed a top p s (.ret d) t) :
      NativeReturn top a lr (t.reg 30)
  | tail (own : inImage a) (next : inImage b) (run : NativeRun a top lr p s)
      (step : Observed a top p s (.tailCall b.f.start d) t) (rest : NativeReturn top b (t.reg 30) dest) :
      NativeReturn top a lr dest

theorem returns (valid : 8 ≤ top ∧ top ≤ 2^64) (r : NativeReturn top a lr dest) :
    Trace env inImage a lr dest := by
  induction r with
  | ret own run step => exact .ret (localRun own valid run) (projects own valid step)
  | tail own next run step _ ih => exact .tail (localRun own valid run) (projects own valid step) next ih

theorem physicalContinuation (member : r ∈ PhysicalCalls.refs) (valid : 8 ≤ top ∧ top ≤ 2^64)
    (slide oldLR : W)
    (step : dispatch r.site.word (slide + BitVec.ofNat 64 r.site.pc) oldLR = some (pc,lr))
    (run : NativeReturn top r.dst lr dest) :
    (r.site.pc,r.site.word) ∈ r.src.f.code ∧ pc = slide + BitVec.ofNat 64 r.dst.f.start ∧
    dest = (if r.site.link then slide + BitVec.ofNat 64 r.site.pc + 4 else oldLR) :=
  PhysicalCalls.linkedReturnTarget member slide oldLR step (returns valid run)

open Lean in
run_cmd do
  for th in [``physicalContinuation,``natFootprint,``wordFootprint,``storeStep,``readOnly] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end Norito.Release.PhysicalReturns
