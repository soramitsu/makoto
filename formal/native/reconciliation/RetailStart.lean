import RetailPacket

/-! The parser used by the replay executable checks widths and the
mapped address range before allowing instruction zero. -/
namespace NiuePay.RetailStart
open RetailRunner (State boot initialized step)
open RetailPacket (Run views)
open RetailRefinement (view Valid)
open RetailBackend (bounded values)
open SegmentRetail (Bytes point offset)
open OperationalRetail (lift configured)
open OperationalMachine (Banks)
open OperationalEffects (machine)
open RetailPublication (program)
open RetailColumns (atStep)
set_option autoImplicit false

variable {b raw : ByteArray} {s : State} {states : Nat → State} {fixed : Bytes}

theorem checked (ok : boot b = some s) : initialized s = true := by
  unfold boot at ok
  cases h : RetailRunner.parseBoot b with
  | none => simp [h] at ok
  | some t =>
    by_cases pass : initialized t = true
    · simp [h,Option.filter,pass] at ok
      exact ok ▸ pass
    · simp [h,Option.filter,pass] at ok

theorem ready (ok : boot b = some s) :
    Valid s.toState ∧ s.pc = 0x100177628 ∧ s.pos = 0 ∧ s.regions.size = 13 := by
  have h := checked ok
  simp only [initialized,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨pc,pos⟩,size⟩,width⟩,regions⟩,_⟩ := h
  refine ⟨⟨by rw [pc]; decide,size,?_⟩,pc,pos,regions⟩
  intro i hi
  exact (of_decide_eq_true (width i hi)).2

theorem mapped (ok : boot b = some s) : OperationalGuard.Mapped (view s.toState).mem := by
  have h := checked ok
  simp only [initialized,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  intro a value found
  change ((RetailBytes.readByte s.regions a.toNat).map UInt8.toBitVec) = some value at found
  unfold RetailBytes.readByte at found
  split at found <;> try contradiction
  rename_i obj hit
  have member : obj ∈ s.regions.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)
  have limits := h.2 obj member
  split at found <;> try contradiction
  have upper : a.toNat-obj.lo < obj.bytes.size := by
    by_cases inRange : a.toNat-obj.lo < obj.bytes.size
    · exact inRange
    · simp [getElem?_neg obj.bytes (a.toNat-obj.lo) inRange] at found
  omega

/-- The environment must still establish the seed, code and checkpoint
identities. One boot and successive checks supply the transition and
initial validity premises. -/
structure Replay (b raw : ByteArray) (states : Nat → State) (fixed : Bytes) : Prop where
  opening : boot b = some (states 0)
  input : RetailSeed.Loaded (views states 0).mem
  entry : views states 0 = point fixed 0
  code : RetailTrace.Loaded RetailTraceData.pages (views states 0).mem
  seen : ∀ i, i ≤ 33 → ContinuousRetail.Snapshot (views states (offset i)) (point fixed i)
  pcs : (List.range 20069979).map (fun i => (views states i).pc.toNat) =
    RetailTrace.stream RetailTraceData.pieces
  last : (states 20069979).pos = raw.size
  next : ∀ i, i < 20069979 → step raw (states i) i = .ok (states (i+1))

theorem run (h : Replay b raw states fixed) : Run raw states fixed :=
  ⟨(ready h.opening).1,h.input,h.entry,h.code,h.seen,h.pcs,(ready h.opening).2.2.1,h.last,h.next⟩

theorem publication {x y : Banks} (h : Replay b raw states fixed) (initial : configured x)
    (change : HiddenState.VaryOnly HiddenRegisters.excluded x.cells y.cells) (j : Fin 96) :
    (atStep (machine program) (lift (views states) y 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  RetailPacket.publication (run h) initial change j

#print axioms checked
#print axioms ready
#print axioms mapped
#print axioms run
#print axioms publication
end NiuePay.RetailStart
