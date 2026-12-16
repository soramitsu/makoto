import AcquireEntry
import AcquireCopy
import AcquireImage

/-!
Connect the actual successful copy to the caller's opening condition.
Lengths are zero. No initialization of payload bytes is required.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def transferAll (x : Regs) (m : Memory) :=
  copy m (cells x) (resultSlot x)

abbrev complete (x : Regs) (k : Nat) := requested x = 0 ∨ k = 8

theorem copyCode : (Image.scratchWords.drop 174).take 18 = copyWords ∧
    Image.scratchWords[192]? = some (0x14000000 + (2^26+154-192)) := by decide +kernel

theorem run (x : Regs) (m : Memory) :
    runCopy ((Image.scratchWords.drop 174).take 18) m (home x) (resultSlot x) =
      some (transferAll x m) := by
  rw [copyCode.1]
  exact executed m (home x) (resultSlot x)

variable {x : Regs} {slide : Word} {a m : Memory} {b : Bases} {k : Nat}

theorem Frame.endSaves (h : Frame x (base x slide a) m) (r : Room x) :
    Lifetime.Failure.Preserved (incoming x slide) (localRegs x slide) (Bridge.Init.start x a)
      (transferAll x m) := by
  intro i hi
  obtain ⟨p,fit,_⟩ := r.output
  have valid := r.localFit
  change transferAll x m (offset (home x) (224+i)) = _
  rw [transferAll,untouched m fit (.inl (by rw [addr (by omega)]; omega))]
  exact h.saves r i hi

theorem Frame.outer (h : Frame x (base x slide a) m) (r : Room x) {q : Word}
    (hit : (totalsArea (Bridge.record (Bridge.Init.sp x))).contains q) :
    transferAll x m q = Bridge.Init.start x a q := by
  obtain ⟨p,fit,_⟩ := r.output
  have top := r.top
  have valid := r.localFit
  have seen := h.ledger r hit
  change (offset (Bridge.Init.sp x) 128).toNat ≤ q.toNat ∧
    q.toNat < (offset (Bridge.Init.sp x) 128).toNat + 96 at hit
  rw [addr (by omega)] at hit
  rw [transferAll,untouched m fit (.inl (by omega)),seen]

theorem Frame.bank (h : Frame x (base x slide a) m) (r : Room x) :
    Bridge.Saves (Bridge.Init.sp x) (Bridge.Init.start x a) (transferAll x m) := by
  intro i hi
  obtain ⟨p,fit,_⟩ := r.output
  have top := r.top
  have valid := r.localFit
  rw [transferAll,untouched m fit (.inr (by rw [addr (by omega)]; omega))]
  apply h.caller r
  all_goals rw [addr (by omega)]; omega

theorem opening (r : Room x) (h : Frame x (base x slide a) m)
    (state : Grid m (cells x) (requested x) k b) (full : complete x k)
    (contract : Contract x (requested x) k b) :
    let z := transferAll x m
    Bridge.Opening x a z (vectors (requested x) k b z) (pointers b k) := by
  have size := r.space
  obtain ⟨p,fit,align⟩ := r.output
  obtain ⟨s,span,ok⟩ := r.header
  refine ⟨by omega,r.aligned,contract.away _ size,contract.space _,contract.nonnull 0,
    copied (state.live span ok _) fit align (by omega),mirrors _ _ _ _,fun _ => h.outer r,h.bank r,?_⟩
  intro c hc
  change requested x ≤ if c < k then requested x else 0
  unfold complete at full
  split <;> omega

#print axioms copyCode
#print axioms run
#print axioms Frame.endSaves
#print axioms Frame.outer
#print axioms Frame.bank
#print axioms opening
end NiuePay.A64.Deferred.Capture.Projection.Acquire
