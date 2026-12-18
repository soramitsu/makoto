import BridgeLayout

/-!
The caller places the ledger 128 bytes above SP. The adapter passes
the first seven descriptor addresses in registers and the last at its
outgoing SP. Build the deferred callee's view directly on the memory
left by those descriptor stores. The caller may reuse a larger
allocation than the live prefix supplied on this call.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory DescriptorMemory
open AdapterGuard (ready)
open View480 (call slice)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option format.width 200

variable {v : Vectors} {b : Bases} {m : Memory} {y z : Regs} {n : Lengths}
  {rows : List Row} {c : Nat}

private theorem encoding (y : Regs) (n : Lengths) (b : Bases) (rows : List Row) (hc : c < 8) :
    Bytes.width c = stride (ColumnMemory.wide c) ∧
    (slice y b rows).adjusted c = adjusted (ready y n) b c := by
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

/-- This also checks the byte representation of the stacked flags pointer. -/
theorem slots (f : Frame z) (m : Memory) (b : Bases) :
    let a := delivered z m b
    (∀ i, i < 7 → (call a).x (i+1) = Bytes.descriptorAddr (call a) i) ∧
    Bytes.Stored a.mem (call a).sp.toNat (Bytes.descriptorAddr (call a) 7) ∧
    ∀ c, c < 8 →
      Bytes.Stored a.mem ((call a).sp.toNat + Bytes.slot c) (adjusted z b c) ∧
      Bytes.Stored a.mem ((call a).sp.toNat + Bytes.slot c + 8) (z 9) := by
  have d := readback (b := b) (m := m) f
  have size : (stack z).toNat + 160 < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq f.fit) (z 31).isLt
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · exact Record.stored (d.argumentAt 7 (by decide)) (show (stack z).toNat + 8 ≤ 2^64 by omega)
  intro i hi
  have limit : Bytes.slot i + 16 ≤ 160 := by unfold Bytes.slot; omega
  have base : (ptr z i).toNat = (stack z).toNat + Bytes.slot i :=
    f.position (show Bytes.slot i < 160 by omega)
  have count : (offset (ptr z i) 8).toNat = (stack z).toNat + Bytes.slot i + 8 :=
    (Bytes.offsetExact (by omega)).trans (by rw [base])
  change Bytes.Stored _ ((stack z).toNat + Bytes.slot i) _ ∧
    Bytes.Stored _ ((stack z).toNat + Bytes.slot i + 8) _
  rw [← count, ← base]
  exact ⟨Record.stored (d.fields hi).1 (by omega), Record.stored (d.fields hi).2 (by omega)⟩

theorem isolated (l : Layout (y 31) v b) (record : y 0 = offset (y 31) 128)
    (src : Backing m b n rows) (capacity : ∀ i, i < 8 → rows.length ≤ (v i).cap)
    (hc : c < 8) :
    (column b n c).separate (area (ready y n)) ∧
    Bytes.Protected (call (delivered (ready y n) m b)) (b c).toNat (rows.length * Bytes.width c) := by
  have cap := Nat.mul_le_mul_right (stride (ColumnMemory.wide c)) (capacity c hc)
  have sep := l.away c hc
  have loc : (stack y).toNat + 160 = (y 31).toNat := l.frame.fit
  have room := l.room
  have base := congrArg BitVec.toNat record
  rw [l.position (by decide)] at base
  rw [(encoding y n b rows hc).1]
  simp only [Region.stop,allocation] at sep
  change ((column b n c).stop ≤ (stack y).toNat ∨ (stack y).toNat + 160 ≤ (b c).toNat) ∧
    Bytes.Apart (b c).toNat (rows.length * stride (ColumnMemory.wide c)) (y 0).toNat 96 ∧
    Bytes.Apart (b c).toNat (rows.length * stride (ColumnMemory.wide c)) ((stack y).toNat - 144) 144
  simp only [Region.stop,column,← src.size,Bytes.Apart]
  omega

theorem view (l : Layout (y 31) v b) (record : y 0 = offset (y 31) 128)
    (src : Backing m b n rows) (capacity : ∀ i, i < 8 → rows.length ≤ (v i).cap)
    (range : validRange n (y 2) (y 3)) :
    Bytes.View (delivered (ready y n) m b).mem (call (delivered (ready y n) m b))
      (slice y b rows) := by
  have f : Frame (ready y n) := ⟨l.frame.room,l.frame.aligned⟩
  have sep := fun (i : Nat) (hi : i < 8) => isolated l record src capacity hi
  have backed := backingAfter f src (fun i hi => (sep i hi).1)
  obtain ⟨regs,last,fields⟩ := slots f m b
  have top : (stack y).toNat + 160 = (y 31).toNat := l.frame.fit
  have room := l.room
  have bound := l.fit
  have align := l.aligned
  have base := congrArg BitVec.toNat record
  rw [l.position (by decide)] at base
  refine ⟨?_,?_,?_,?_,regs,last,?_,?_,?_,?_,fun i hi => (sep i hi).2,?_⟩
  · change 144 ≤ (stack y).toNat ∧ (stack y).toNat + 160 ≤ 2^64 ∧ (stack y).toNat % 16 = 0
    omega
  · change (y 0).toNat + 96 ≤ 2^64 ∧ (y 0).toNat % 8 = 0
    omega
  · change Bytes.Apart (y 0).toNat 96 ((stack y).toNat - 144) (144 + 160)
    right
    omega
  · have low : y 2 ≤ y 3 := BitVec.le_def.mpr range.1
    change (y 2).toNat + (y 3 - y 2).toNat ≤ rows.length
    rw [BitVec.toNat_sub_of_le low,src.size,Nat.add_sub_of_le range.1]
    exact range.2.2.1
  · intro i hi
    rw [(encoding y n b rows hi).2]
    exact (fields i hi).1
  · intro i hi
    exact (fields i hi).2
  · intro i hi
    change (b i).toNat + rows.length * Bytes.width i < 2^64
    rw [src.size,(encoding y n b rows hi).1]
    exact src.fits i hi
  · intro i hi
    rw [(encoding y n b rows hi).1]
    exact src.aligned i hi
  · intro k r found i hi j hj
    rw [(encoding y n b rows hi).1] at hj ⊢
    exact backed.initialized k r found i hi j hj

#print axioms slots
#print axioms isolated
#print axioms view
end NiuePay.A64.Deferred.Capture.Projection.Bridge
