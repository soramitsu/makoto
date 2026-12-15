import ClosureFrame
import ClosureCalls

/-!
Derive the three frame boundaries from one region at the incoming SP.
The columns and their Rust vector headers are required to be outside
that region only on entry. No independent vector header or initialized
totals are assumed for later calls.
-/
namespace NiuePay.A64.ClosureMemory
open NiuePay.Batch ColumnMemory RecordMemory ClosureFrame
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def space (x : Regs) : Region := ⟨x 31 - 464, 464⟩
def vectorArea (cols : Word) : Region := ⟨cols, 192⟩
def batchSP (x : Regs) := sp x - 160

structure Private (x : Regs) (cols : Word) (b : Bases) (n : Lengths) : Prop where
  frame : Frame x
  room : 464 ≤ (x 31).toNat
  vectors : (vectorArea cols).separate (space x)
  columns : ∀ c, c < 8 → (column b n c).separate (space x)

structure Header (m : Memory) (cols : Word) (b : Bases) (n : Lengths) : Prop where
  fit : (vectorArea cols).stop ≤ 2^64
  aligned : cols.toNat % 8 = 0
  data : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset cols (24*c + 8 + i)) = some (lane (b c) i)
  sizes : ∀ c v, lengthAt n c = some v → ∀ i, i < 8 →
    m (offset cols (24*c + 16 + i)) = some (lane v i)

variable {x y : Regs} {m z : Memory} {cols : Word} {b : Bases} {n : Lengths}
  {rows : List Row}

theorem splitStack (p : Private x cols b n) :
    (space x).base.toNat + 128 = (batchSP x).toNat ∧
    (batchSP x).toNat + 160 = (sp x).toNat ∧ (space x).stop = (x 31).toNat := by
  have room := p.room
  have pos := (spBounds p.frame).1
  have low : (464 : Word) ≤ x 31 := BitVec.le_def.mpr room
  have high : (160 : Word) ≤ sp x :=
    BitVec.le_def.mpr (show 160 ≤ (sp x).toNat by omega)
  simp only [space, Region.stop, batchSP, BitVec.toNat_sub_of_le low,
    BitVec.toNat_sub_of_le high]
  change (x 31).toNat - 464 + 128 = (sp x).toNat - 160 ∧
    (sp x).toNat - 160 + 160 = (sp x).toNat ∧ (x 31).toNat - 464 + 464 = _
  omega

theorem separation (p : Private x cols b n) :
    Separation b n .carry (sp x) (batchSP x) := by
  obtain ⟨a, e, i⟩ := splitStack p
  have top := (spBounds p.frame).1
  have fits : Layout.carry.frameSize ≤ (batchSP x).toNat :=
    show 128 ≤ (batchSP x).toNat by omega
  refine ⟨p.frame.valid.fits, fits, ?_⟩
  intro c hc
  have apart := p.columns c hc
  have cut := frameExact fits
  have pos : (frameArea .carry (batchSP x)).base.toNat + 128 = (batchSP x).toNat := cut
  unfold Region.separate at apart ⊢
  rw [cut]
  change (_ ≤ (sp x).toNat ∨ (sp x).toNat + 96 ≤ _) ∧ _
  omega

private theorem disjoint {r : Region} (p : Private x cols b n) (sep : r.separate (space x))
    {q : Word} (inside : r.contains q) : ¬(area x).contains q := by
  obtain ⟨a, e, i⟩ := splitStack p
  have top := (spBounds p.frame).1
  unfold Region.separate at sep
  unfold Region.contains at inside
  change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176)
  omega

theorem backing (p : Private x cols b n) (src : Backing m b n rows) :
    Backing (startMem x m cols) b n rows := by
  refine ⟨src.size, src.fits, src.aligned, ?_⟩
  intro j r found c hc i lt
  have inside : (column b n c).contains
      (BitVec.ofNat 64 ((b c).toNat + j * stride (ColumnMemory.wide c) + i)) := by
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [src.size] at bound
    have size := Nat.mul_le_mul_right (stride (ColumnMemory.wide c))
      (show j + 1 ≤ n.kind.toNat from bound)
    rw [Nat.succ_mul] at size
    have fit := src.fits c hc
    simp only [Region.contains, Region.stop, column, BitVec.toNat_ofNat] at fit ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [outsideFrame p.frame _ (disjoint p (p.columns c hc) inside),
    src.initialized j r found c hc i lt]

theorem Header.keep (h : Header m cols b n) (p : Private x cols b n)
    (eq : ∀ q, ¬(area x).contains q → z q = m q) : Header z cols b n := by
  have unchanged : ∀ j, j < 192 → z (offset cols j) = m (offset cols j) := by
    intro j hj
    apply eq
    apply disjoint p p.vectors
    have fits : cols.toNat + 192 ≤ 2^64 := h.fit
    have pos : (offset cols j).toNat = cols.toNat + j := by
      rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega)]
    change cols.toNat ≤ _ ∧ _ < cols.toNat + 192
    omega
  refine ⟨h.fit, h.aligned, ?_, ?_⟩
  · intro c hc i hi
    rw [unchanged _ (by omega), h.data c hc i hi]
  · intro c v hv i hi
    have hc : c < 8 := by
      apply Classical.byContradiction
      intro large
      have no : lengthAt n c = none := by
        have : c = 8 + (c - 8) := by omega
        rw [this, Nat.add_comm]
        rfl
      rw [no] at hv
      contradiction
    rw [unchanged _ (by omega), h.sizes c v hv i hi]

theorem Header.store (h : Header m cols b n) (p : Private x cols b n)
    (t : Totals) {order : List Nat} (perm : order.Perm slots) :
    Header (writeFields m (sp x) t order) cols b n := by
  apply h.keep p
  intro q away
  rw [byteImage p.frame.valid _ _ perm, if_neg]
  change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176) at away
  omega

theorem launch (p : Private x cols b n) (h : Header m cols b n)
    (st : y 31 = sp x) (record : y 0 = sp x) (ref : y 1 = cols) :
    DescriptorMemory.Frame y ∧ DescriptorMemory.Columns (AdapterGuard.input y) m b n ∧
    (DescriptorMemory.area y).separate (totalsArea (y 0)) ∧
    Separation b n .carry (y 0) (DescriptorMemory.stack y) := by
  obtain ⟨a, e, i⟩ := splitStack p
  have top := spBounds p.frame
  have f : DescriptorMemory.Frame y := by
    constructor <;> rw [st] <;> omega
  have atStack : DescriptorMemory.stack y = batchSP x := by
    change y 31 - 160 = _
    rw [st]
    rfl
  have sep : (vectorArea cols).separate (DescriptorMemory.area y) := by
    have away := p.vectors
    unfold Region.separate at away ⊢
    rw [f.fit, st]
    change _ ≤ (DescriptorMemory.stack y).toNat ∨ _
    rw [atStack]
    omega
  have hdr : Header m (y 1) b n := ref.symm ▸ h
  refine ⟨f, ⟨hdr.fit, hdr.aligned, ?_, hdr.data, hdr.sizes⟩, ?_, ?_⟩
  · change (vectorArea (y 1)).separate (DescriptorMemory.area y)
    rw [ref]
    exact sep
  · exact .inl (Nat.le_of_eq (f.fit.trans (congrArg BitVec.toNat (st.trans record.symm))))
  · rw [atStack, record]
    exact separation p

#print axioms splitStack
#print axioms separation
#print axioms backing
#print axioms Header.keep
#print axioms Header.store
#print axioms launch
end NiuePay.A64.ClosureMemory
