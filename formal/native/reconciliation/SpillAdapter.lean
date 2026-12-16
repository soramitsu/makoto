import DeferredHandoff

/-!
After the deferred batch has updated the record and its 144-byte
private frame, the adapter reloads FP and LR from the same physical
memory. The only bound needed for the private writes is that they
are strictly below the adapter's SP.
-/
namespace NiuePay.A64.Deferred.Spill
open NiuePay.Batch ColumnMemory DescriptorMemory
open AdapterGuard (ready)
open View480 (call)
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

variable {x y : Regs} {b : Bases} {n : Lengths} {m z : Memory}

/-- The descriptor writes and stacked argument end before the saves. -/
private theorem copied (f : Frame x) (p : Word) (lo : (stack x).toNat + 144 ≤ p.toNat)
    (data : Nat → Word) (keys : List Nat) (base : Memory)
    (bound : ∀ i ∈ keys, i + 8 ≤ 144) :
    keys.foldl (fun mem i => write64 mem (offset (stack x) i) (data i)) base p = base p := by
  induction keys generalizing base with
  | nil => rfl
  | cons i rest ih =>
    have fit := bound i List.mem_cons_self
    have tail := fun k h => bound k (List.mem_cons_of_mem i h)
    rw [List.foldl_cons, ih _ tail, write64, f.position (by omega : i < 160), if_neg (by omega)]

private theorem retained (f : Frame x)
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : Bytes.Writes (delivered x m b).mem z (call (delivered x m b)))
    (p : Word) (lo : (stack x).toNat + 144 ≤ p.toNat)
    (hi : p.toNat < (stack x).toNat + 160) :
    z p = DescriptorMemory.saved x m p := by
  have before : (delivered x m b).mem p = DescriptorMemory.saved x m p := by
    apply copied f p lo
    decide
  refine Eq.trans ?_ before
  apply Classical.byContradiction
  intro diff
  have whereAt := writes p diff
  change ((x 0).toNat ≤ p.toNat ∧ p.toNat < (x 0).toNat + 96) ∨
    ((stack x).toNat - 144 ≤ p.toNat ∧ p.toNat < (stack x).toNat) at whereAt
  change (stack x).toNat + 160 ≤ (x 0).toNat ∨ (x 0).toNat + 96 ≤ (stack x).toNat at sep
  omega

theorem restore (f : Frame x)
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : Bytes.Writes (delivered x m b).mem z (call (delivered x m b))) :
    read64 z (offset (stack x) 144) = some (x 29) ∧
    read64 z (offset (stack x) 152) = some (x 30) := by
  have pos (k i : Nat) (hk : k + i < 160) :
      (offset (offset (stack x) k) i).toNat = (stack x).toNat + k + i := by
    have move : offset (offset (stack x) k) i = offset (stack x) (k+i) := by
      simp [offset, BitVec.ofNat_add, BitVec.add_assoc]
    rw [move, f.position hk, Nat.add_assoc]
  have first := f.position (by decide : 144 < 160)
  have second := f.position (by decide : 152 < 160)
  have pair : DescriptorMemory.saved x m =
      write64 (write64 m (offset (stack x) 144) (x 29)) (offset (stack x) 152) (x 30) := by
    rw [show offset (stack x) 152 = offset (offset (stack x) 144) 8 from
      by simp [offset, BitVec.add_assoc]]
    rfl
  constructor
  · apply littleEndian
    intro i hi
    have atByte := pos 144 i (by omega)
    rw [retained f sep writes _ (by omega) (by omega), pair, write64, if_neg (by omega),
        write64, if_pos (by omega), atByte, first, Nat.add_sub_cancel_left]
  · apply littleEndian
    intro i hi
    have atByte := pos 152 i (by omega)
    rw [retained f sep writes _ (by omega) (by omega), pair, write64, if_pos (by omega),
        atByte, second, Nat.add_sub_cancel_left]

private theorem back {a : Arguments} (f : Frame x) (v : Columns x m b n)
    (run : DescriptorMemory.execute adapterWords x m = some a)
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : Bytes.Writes a.mem z (call a))
    (r : Regs) (sp : r 31 = a.sp) :
    AdapterExit.epilogue AdapterExit.returnWords r z =
      some ⟨x 31, x 29, x 30, x 30, r 0, r 1⟩ := by
  rw [DescriptorMemory.prepare f v] at run
  cases Option.some.inj run
  change r 31 = stack x at sp
  obtain ⟨fp, lr⟩ := restore f sep writes
  have same : offset (offset (stack x) 144) 8 = offset (stack x) 152 := by
    simp [offset, BitVec.add_assoc]
  have top : offset (stack x) 160 = x 31 := BitVec.sub_add_cancel _ _
  change (do
    let savedFP ← read64 z (offset (r 31) 144)
    let savedLR ← read64 z (offset (offset (r 31) 144) 8)
    return (⟨offset (r 31) 160, savedFP, savedLR, savedLR, r 0, r 1⟩ : AdapterExit.Return)) = _
  rw [sp, same, fp, lr, top]
  rfl

theorem returned {out : Outcome Totals}
    (f : Frame (ready y n))
    (v : Columns (ready y n) m b n)
    (run : DescriptorMemory.execute adapterWords (ready y n) m = some (delivered (ready y n) m b))
    (sep : (area y).separate (totalsArea (y 0)))
    (writes : Bytes.Writes (delivered (ready y n) m b).mem z (call (delivered (ready y n) m b)))
    (slide : Word) :
    AdapterCall.resumeAt slide (slide + (AdapterCall.start + 72*4))
        (Handoff.live y slide out) z = some (Handoff.resume y out) := by
  unfold AdapterCall.resumeAt
  rw [AdapterCall.endian]
  simp only [bind, Option.bind_some, if_true, (AdapterCall.binding slide).2.2.2]
  exact back f v run sep writes (Handoff.live y slide out) rfl

#print axioms restore
#print axioms returned
end NiuePay.A64.Deferred.Spill
