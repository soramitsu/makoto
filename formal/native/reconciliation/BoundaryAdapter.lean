import BoundaryImage
import SpillAdapter

/-!
Interpret the relocated adapter between the caller's two cut points.
Assume the live headers and the ABI register bank at entry. For the
return, allow any callee effects satisfying the physical write bound,
stack restoration and correct link and return registers. The status
register may have arbitrary bits above bit seven.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Boundary
open NiuePay.Batch ColumnMemory DescriptorMemory AdapterGuard
open AdapterCall (Handoff bl lengths)
open DeltaStream (shape)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option format.width 200

def send (slide : Word) (x : Regs) (m : Memory) : Option Handoff := do
  let .forward y ← check (Image.adapter.take 34) x m | none
  let a ← DescriptorMemory.execute ((Image.adapter.drop 34).take 37) y m
  let (pc,lr) ← Image.adapter[71]?.bind fun w => bl w (slide + 0x100007678)
  return ⟨a,pc,lr⟩

def resume (slide : Word) (z : Regs) (m : Memory) :=
  if z 30 = slide + 0x10000767c then AdapterExit.epilogue (Image.adapter.drop 72) z m
  else none

variable {x : Regs} {m : Memory} {b : Bases} {n : Lengths}

theorem header (v : Columns (input x) m b n) :
    read64 m (offset (x 1) 16) = some n.kind := by
  apply littleEndian
  intro i h
  rw [show offset (offset (x 1) 16) i = offset (x 1) (16+i) by
    simp [offset,BitVec.add_assoc,BitVec.ofNat_add]]
  exact v.lengths 0 n.kind rfl i h

theorem guard (f : Frame x) (v : Columns (input x) m b n) (slide : Word) :
    send slide x m = if validRange n (x 2) (x 3) then
      some ⟨delivered (ready x n) m b,slide + 0x100039618,slide + 0x10000767c⟩
    else none := by
  obtain ⟨_,g,d,call,_⟩ := Image.binding slide
  have pre := guardResult (x := x) (n := n) v.lengths
  unfold send
  rw [g,d,call,pre]
  split <;> rename_i good
  · obtain ⟨_,_,_,_,ok⟩ := launch f v (pre.trans (if_pos good))
    simp only [bind,Option.bind_some,ok]
    rfl
  · rfl

/-- For the selected span, the kind length load supplies x3.
All eight lengths are then read from the adapter's output descriptors. -/
theorem forwarded {len lo : Nat} {s : Totals}
    (size : len < 2^64) (active : lo < len)
    (f : Frame x) (v : Columns (input x) m b (shape (upperIndex 65535 len lo - lo)))
    (start : x 2 = 0) (load : read64 m (offset (x 1) 16) = some (x 3))
    (rep : RecordMemory.Represents m (x 0) s)
    (sep : (area x).separate (totalsArea (x 0))) (slide : Word) :
    let n := shape (upperIndex 65535 len lo - lo)
    ∃ a, x 3 = count fixed (reg len) (reg lo) ∧
      send slide x m = some ⟨a,slide + 0x100039618,slide + 0x10000767c⟩ ∧
      lengths a = some n ∧ RecordMemory.Represents a.mem a.totals s := by
  let k := upperIndex 65535 len lo - lo
  have eq : x 3 = reg k := Option.some.inj (load.symm.trans (header v))
  have small : k ≤ 65535 := by unfold k upperIndex; omega
  have width : (reg k).toNat = k := fits (by omega)
  have good : validRange (shape k) (x 2) (x 3) := by
    rw [start,eq]
    refine ⟨Nat.zero_le _,?_,Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [width]
    exact Nat.le_trans (Nat.sub_le _ _) small
  have pre := guardResult (x := x) (n := shape k) v.lengths
  obtain ⟨_,_,frame,_,_⟩ := launch f v (pre.trans (if_pos good))
  have passed := AdapterCall.inputs (x := ready x (shape k)) frame rep sep b
  have selected : ready x (shape k) 9 = reg k := by
    change x 3 - x 2 = reg k
    rw [eq,start]
    exact BitVec.sub_zero _
  rw [selected] at passed
  have entered := (guard f v slide).trans (if_pos good)
  have selectedCount : x 3 = count fixed (reg len) (reg lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [eq,width,(span size active).2.1]
    unfold k upperIndex
    omega
  exact ⟨_,selectedCount,entered,passed⟩

/-- Return via the relinked fallthrough. The caller sees the original
FP and LR and the two register values that determine the next edge. -/
theorem restored {post : Memory} (f : Frame x)
    (v : Columns (input x) m b n) (valid : validRange n (x 2) (x 3))
    (sep : (area x).separate (totalsArea (x 0)))
    (writes : Bytes.Writes (delivered (ready x n) m b).mem post
      (View480.call (delivered (ready x n) m b)))
    (slide : Word) (z : Regs) (sp : z 31 = stack x) (lr : z 30 = slide + 0x10000767c) :
    resume slide z post = some ⟨x 31,x 29,x 30,x 30,z 0,z 1⟩ := by
  have pre := guardResult (x := x) (n := n) v.lengths
  obtain ⟨_,_,frame,_,_⟩ := launch f v (pre.trans (if_pos valid))
  obtain ⟨fp,link⟩ := Spill.restore frame sep writes
  have same : offset (offset (stack x) 144) 8 = offset (stack x) 152 := by
    simp [offset,BitVec.add_assoc]
  have top : offset (stack x) 160 = x 31 := BitVec.sub_add_cancel _ _
  change read64 post (offset (stack x) 144) = some (x 29) at fp
  change read64 post (offset (stack x) 152) = some (x 30) at link
  rw [resume,if_pos lr,(Image.binding slide).2.2.2.2]
  change (do
    let savedFP ← read64 post (offset (z 31) 144)
    let savedLR ← read64 post (offset (offset (z 31) 144) 8)
    return (⟨offset (z 31) 160,savedFP,savedLR,savedLR,z 0,z 1⟩ : AdapterExit.Return)) = _
  rw [sp,same,fp,link,top]
  rfl

#print axioms header
#print axioms guard
#print axioms forwarded
#print axioms restored
end NiuePay.A64.Deferred.Capture.Projection.Boundary
