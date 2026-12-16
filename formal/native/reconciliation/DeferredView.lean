import ClosureMemory
import DeferredRecord

/-!
Join the optimized Rust adapter to the deferred batch. The only
separation assumptions on the input columns and vector headers refer
to the single 480-byte region at the original caller's SP. Descriptor
bytes and register arguments are derived from the executed setup.
-/
namespace NiuePay.A64.Deferred.View480
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureMemory (batchSP Header vectorArea)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def space (x : Regs) : Region := ⟨x 31 - 480, 480⟩

structure Private (x : Regs) (cols : Word) (b : Bases) (n : Lengths) : Prop where
  frame : ClosureFrame.Frame x
  room : 480 ≤ (x 31).toNat
  vectors : (vectorArea cols).separate (space x)
  columns : ∀ c, c < 8 → (column b n c).separate (space x)

def call (a : DescriptorMemory.Arguments) : Bytes.Call :=
  ⟨a.sp, fun r => match r with
    | 0 => a.totals
    | 1 => a.x1
    | 2 => a.x2
    | 3 => a.x3
    | 4 => a.x4
    | 5 => a.x5
    | 6 => a.x6
    | 7 => a.x7
    | _ => 0⟩

def slice (y : Regs) (b : Bases) (rows : List Row) : Bytes.Slice :=
  ⟨b, rows, y 2, y 3 - y 2⟩

variable {x y : Regs} {cols : Word} {b : Bases} {n : Lengths} {m : Memory}
  {rows : List Row} {t : Totals} {c : Nat}

theorem selected (b : Bases) (rows : List Row) (range : validRange n (y 2) (y 3)) :
    (slice y b rows).selected = selection rows (y 2) (y 3) := by
  simp only [slice, Bytes.Slice.selected, selection, BitVec.toNat_sub_of_le
    (show y 2 ≤ y 3 from BitVec.le_def.mpr range.1)]

private theorem inner (room : 480 ≤ (x 31).toNat) {r : Region}
    (sep : r.separate (space x)) : r.separate (ClosureMemory.space x) := by
  have a : (480 : Word) ≤ x 31 := BitVec.le_def.mpr room
  have b : (464 : Word) ≤ x 31 :=
    BitVec.le_def.mpr (show 464 ≤ (x 31).toNat by omega)
  simp only [Region.separate, Region.stop, space, ClosureMemory.space,
    BitVec.toNat_sub_of_le a, BitVec.toNat_sub_of_le b,
    show (480 : Word).toNat = 480 from rfl, show (464 : Word).toNat = 464 from rfl] at sep ⊢
  omega

theorem Private.prior (p : Private x cols b n) : ClosureMemory.Private x cols b n :=
  ⟨p.frame, Nat.le_trans (by decide) p.room, inner p.room p.vectors,
   fun c hc => inner p.room (p.columns c hc)⟩

theorem splitStack (p : Private x cols b n) :
    (space x).base.toNat + 144 = (batchSP x).toNat ∧
    (batchSP x).toNat + 160 = (sp x).toNat ∧ (space x).stop = (x 31).toNat := by
  have fit : (480 : Word) ≤ x 31 := BitVec.le_def.mpr p.room
  have room := p.room
  have height := (spBounds p.frame).1
  have mid := (ClosureMemory.splitStack p.prior).2.1
  simp only [space, Region.stop, BitVec.toNat_sub_of_le fit,
    show (480 : Word).toNat = 480 from rfl]
  omega

private theorem width (hc : c < 8) : Bytes.width c = stride (ColumnMemory.wide c) := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem adjusted (y : Regs) (n : Lengths) (b : Bases) (rows : List Row) (hc : c < 8) :
    (slice y b rows).adjusted c = DescriptorMemory.adjusted (AdapterGuard.ready y n) b c := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem stackEq (n : Lengths) (st : y 31 = sp x) :
    DescriptorMemory.stack (AdapterGuard.ready y n) = batchSP x := by
  change y 31 - 160 = sp x - 160
  rw [st]

private theorem regions (p : Private x cols b n) (src : Backing m b n rows)
    (hc : c < 8) :
    Bytes.Apart (b c).toNat (rows.length * Bytes.width c) (sp x).toNat 96 ∧
    Bytes.Apart (b c).toNat (rows.length * Bytes.width c) ((batchSP x).toNat - 144) 144 ∧
    (column b n c).separate ⟨batchSP x, 160⟩ := by
  obtain ⟨lo, mid, high⟩ := splitStack p
  have top := (spBounds p.frame).1
  have sep := p.columns c hc
  rw [src.size, width hc]
  unfold Region.separate at sep
  change (column b n c).stop ≤ _ ∨ _ ≤ (b c).toNat at sep
  change ((column b n c).stop ≤ _ ∨ _ ≤ _) ∧ ((column b n c).stop ≤ _ ∨ _ ≤ _) ∧
    ((column b n c).stop ≤ (batchSP x).toNat ∨ (batchSP x).toNat + 160 ≤ (b c).toNat)
  omega

private theorem opening {z : Regs}
    (f : DescriptorMemory.Frame z) (sep : (DescriptorMemory.area z).separate (totalsArea (z 0)))
    (rep : RecordMemory.Represents m (z 0) t) :
    RecordMemory.Represents (DescriptorMemory.delivered z m b).mem (z 0) t := by
  refine ⟨rep.toValid, ?_⟩
  intro i hi
  rw [DescriptorMemory.outsideFrame f, rep.bytes i hi]
  intro outside
  unfold Region.separate at sep
  change _ ≤ (z 0).toNat ∨ (z 0).toNat + 96 ≤ _ at sep
  unfold Region.contains at outside
  rw [rep.toValid.address hi] at outside
  omega

private theorem descriptorWords {z : Regs} {a : DescriptorMemory.Arguments}
    (f : DescriptorMemory.Frame z) (d : DescriptorMemory.Descriptors z b a m)
    (hc : c < 8) :
    Bytes.Stored m ((DescriptorMemory.stack z).toNat + Bytes.slot c)
      (DescriptorMemory.adjusted z b c) ∧
    Bytes.Stored m ((DescriptorMemory.stack z).toNat + Bytes.slot c + 8) (z 9) := by
  have size : (DescriptorMemory.stack z).toNat + 160 < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq f.fit) (z 31).isLt
  have limit : Bytes.slot c + 16 ≤ 160 := by unfold Bytes.slot; omega
  have ptr : (DescriptorMemory.ptr z c).toNat =
      (DescriptorMemory.stack z).toNat + Bytes.slot c :=
    f.position (show Bytes.slot c < 160 by omega)
  have count : (offset (DescriptorMemory.ptr z c) 8).toNat =
      (DescriptorMemory.stack z).toNat + Bytes.slot c + 8 :=
    (Bytes.offsetExact (by omega)).trans (by rw [ptr])
  rw [← count, ← ptr]
  exact ⟨Record.stored (d.fields hc).1 (by omega), Record.stored (d.fields hc).2 (by omega)⟩

private theorem header {z : Regs} (f : DescriptorMemory.Frame z) :
    let a := DescriptorMemory.delivered z m b
    (∀ c, c < 7 → (call a).x (c+1) = Bytes.descriptorAddr (call a) c) ∧
    Bytes.Stored a.mem (call a).sp.toNat (Bytes.descriptorAddr (call a) 7) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · have tail : (DescriptorMemory.stack z).toNat + 160 < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq f.fit) (z 31).isLt
    exact Record.stored ((DescriptorMemory.readback (m := m) (b := b) f).argumentAt 7 (by decide))
      (show (DescriptorMemory.stack z).toNat + 8 ≤ 2^64 by omega)

private theorem view (p : Private x cols b n) (src : Backing m b n rows)
    (st : y 31 = sp x) (record : y 0 = sp x) (range : validRange n (y 2) (y 3))
    (f : DescriptorMemory.Frame (AdapterGuard.ready y n)) :
    let a := DescriptorMemory.delivered (AdapterGuard.ready y n) m b
    Bytes.View a.mem (call a) (slice y b rows) := by
  let z := AdapterGuard.ready y n
  let a := DescriptorMemory.delivered z m b
  let args := call a
  have pos : args.sp = batchSP x := stackEq n st
  have tp : args.x 0 = sp x := record
  obtain ⟨lo, mid, high⟩ := splitStack p
  obtain ⟨height, aligned⟩ := spBounds p.frame
  have bound := (x 31).isLt
  have valid := p.frame.valid
  have hd := header (m := m) (b := b) f
  have placed (i : Nat) (hi : i < 8) := descriptorWords f (DescriptorMemory.readback (b := b) (m := m) f) hi
  change Bytes.View a.mem args (slice y b rows)
  refine ⟨?_, ?_, ?_, ?_, hd.1, hd.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pos]
    omega
  · rw [tp]
    exact ⟨valid.fits, valid.aligned⟩
  · rw [tp, pos]
    right
    omega
  · have low : y 2 ≤ y 3 := BitVec.le_def.mpr range.1
    change (y 2).toNat + (y 3 - y 2).toNat ≤ rows.length
    rw [BitVec.toNat_sub_of_le low, src.size, Nat.add_sub_of_le range.1]
    exact range.2.2.1
  · intro i hi
    rw [adjusted y n b rows hi]
    exact (placed i hi).1
  · intro i hi
    exact (placed i hi).2
  · intro i hi
    change (b i).toNat + rows.length * Bytes.width i < 2^64
    rw [src.size, width hi]
    exact src.fits i hi
  · intro i hi
    rw [width hi]
    exact src.aligned i hi
  · intro i hi
    have apart := regions p src hi
    unfold Bytes.Protected
    rw [tp, pos]
    exact ⟨apart.1, apart.2.1⟩
  · intro k r found i hi j hj
    have disjoint : ∀ c, c < 8 → (column b n c).separate (DescriptorMemory.area z) := by
      intro col hc
      rw [DescriptorMemory.area, stackEq n st]
      exact (regions p src hc).2.2
    have backed := DescriptorMemory.backingAfter f src disjoint
    rw [width hi] at hj ⊢
    exact backed.initialized k r found i hi j hj

theorem launch (p : Private x cols b n) (hdr : Header m cols b n)
    (source : Backing m b n rows) (st : y 31 = sp x) (record : y 0 = sp x) (ref : y 1 = cols)
    (rep : RecordMemory.Represents m (y 0) t) (range : validRange n (y 2) (y 3)) :
    let z := AdapterGuard.ready y n
    let a := DescriptorMemory.delivered z m b
    AdapterGuard.check AdapterGuard.guardWords y m = some (.forward z) ∧
    DescriptorMemory.execute DescriptorMemory.adapterWords z m = some a ∧
    Bytes.View a.mem (call a) (slice y b rows) ∧ RecordMemory.Represents a.mem a.totals t := by
  obtain ⟨frame, v, sep, _⟩ := ClosureMemory.launch p.prior hdr st record ref
  have guard : AdapterGuard.check AdapterGuard.guardWords y m =
      some (.forward (AdapterGuard.ready y n)) := by
    rw [AdapterGuard.guardResult (x := y) (n := n) v.lengths, if_pos range]
  obtain ⟨_, _, readyFrame, _, ok⟩ := AdapterGuard.launch frame v guard
  exact ⟨guard, ok, view p source st record range readyFrame, opening readyFrame sep rep⟩

-- With SP = 4096 the old stack starts at 3632, but the two lower
-- words belong to the new callee. An adjacent range below 3616 is safe.
private def boundary (r : Nat) : Word := if r == 31 then 4096 else 0

example : (Region.mk 3616 16).separate (ClosureMemory.space boundary) ∧
    ¬(Region.mk 3616 16).separate (space boundary) ∧
    (Region.mk 3600 16).separate (space boundary) := by
  unfold Region.separate
  decide

#print axioms selected
#print axioms Private.prior
#print axioms splitStack
#print axioms launch
end NiuePay.A64.Deferred.View480
