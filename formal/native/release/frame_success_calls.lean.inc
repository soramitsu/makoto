import FrameSuccessPhysical
import CrcCopyMemory

namespace Norito.Release.FrameSuccess
open Norito.Release Norito.Release.HeaderContract Norito.Release.CrcCopy MakotoPkg.m_frame MakotoPkg.m_payload

local instance (p s n : Int) : Decidable (outside p s n) := by unfold outside;infer_instance

private theorem pointerBound (base n : Word) (valid : base ≤ (18446744073709551615 : Word)-n) :
    base.toNat + n.toNat < 2^64 := by
  have mx : n ≤ (18446744073709551615 : Word) := by change n.toNat ≤ 18446744073709551615;have := n.isLt;omega
  change base.toNat ≤ ((18446744073709551615 : Word)-n).toNat at valid
  rw [BitVec.toNat_sub_of_le mx] at valid
  change base.toNat ≤ 18446744073709551615 - n.toNat at valid
  have := n.isLt;omega

theorem sealLoanBound (r : Args) (l : T_Layout)
    (abi : SealWriterRefusal.valid r.out r.schema r.cap r.sch (reg l) = true) :
    r.out.toNat + r.cap.toNat < 2^64 := by
  simp only [SealWriterRefusal.valid,Bool.and_eq_true,decide_eq_true_eq] at abi
  exact pointerBound _ _ abi.1.1.1.1.2

theorem copyLoanBounds (r : Args) (l : T_Layout)
    (abi : CopyWriterRefusal.valid r.out r.schema r.src r.cap r.sch r.sl (reg l) = true)
    (accepted : CopyWriterRefusal.writeOK (reg l) r.align r.cap r.sch r.sl r.n = true)
    (positive : 0 < r.n.toNat) :
    r.out.toNat+r.cap.toNat < 2^64 ∧ r.src.toNat+r.n.toNat < 2^64 ∧
    (r.out.toNat+r.cap.toNat ≤ r.src.toNat ∨ r.src.toNat+r.n.toNat ≤ r.out.toNat) := by
  simp only [CopyWriterRefusal.valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at abi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,outBound⟩,_⟩,_⟩,_⟩,srcBound⟩,_⟩,_⟩,disjoint⟩ := abi
  simp only [CopyWriterRefusal.writeOK,decide_eq_true_eq,BitVec.le_def] at accepted
  have outRange := pointerBound _ _ outBound
  have srcRange := pointerBound _ _ srcBound
  have sc : r.n.toNat ≤ r.sl.toNat := accepted.1
  have lower : 40 ≤ (start r l).toNat := accepted.2.2.1
  have upper : (start r l).toNat ≤ r.cap.toNat := accepted.2.2.2.1
  have cap : 0 < r.cap.toNat := by omega
  refine ⟨outRange,by omega,?_⟩
  rcases disjoint with (z|z)|(ord|ord)
  · rw [z] at cap;change 0 < 0 at cap;omega
  · rw [z] at sc;change r.n.toNat ≤ 0 at sc;omega
  · left;change (r.out+r.cap).toNat ≤ r.src.toNat at ord;rwa [BitVec.toNat_add_of_lt outRange] at ord
  · right;change (r.src+r.sl).toNat ≤ r.out.toNat at ord;rw [BitVec.toNat_add_of_lt srcRange] at ord;omega

/-- Connect the caller's view at a linked BL to the physical heap at helper entry
    and return. Every location outside the active private frame is observable. -/
structure Call (out cap : Word) (initial : FrameSuccess.Mem) (helper : FrameSuccess.Mem → Word × FrameSuccess.Mem) where
  orig : Heap
  final : Heap
  result : Word
  stack : Int
  stackSize : Int
  unseen : FrameSuccess.Mem
  loan : ∀ j : Word, j.toNat < cap.toNat → outside ((out+j).toNat:Int) stack stackSize
  entered : observe out (fun j => decide (outside ((out+j).toNat:Int) stack stackSize)) unseen orig = initial
  returned : helper initial =
    (result,observe out (fun j => decide (outside ((out+j).toNat:Int) stack stackSize)) unseen final)

theorem sealPhysicalEffect (r : Args) (pre d tail : List Byte) (old : FrameSuccess.Mem) (helper)
    (call : Call r.out r.cap (view (pre++d++tail) old) helper)
    (fits : pre.length+d.length ≤ r.cap.toNat) (nonwrap : r.out.toNat+r.cap.toNat ≤ 2^64)
    (check : call.result = crc (readInput ((r.out.toNat:Int)+pre.length) d.length call.orig))
    (same : ∀ p, outside p call.stack call.stackSize → call.final p = call.orig p) :
    helper (view (pre++d++tail) old) = (crc d,view (pre++d++tail) old) := by
  rw [call.returned]
  apply sealCrcEffect r.out pre d tail old call.unseen _ call.orig call.final call.result (by omega) call.entered
  · intro j lo hi;exact decide_eq_true <| call.loan j (by omega)
  · exact check
  · intro j openAt;exact same _ (of_decide_eq_true openAt)

/-- The immutable source loan is recovered from the same caller view after the
    preceding header write. Disjointness keeps the source in the unchanged region. -/
theorem copyInput (r : Args) (h prior d tail : List Byte) (old : FrameSuccess.Mem) (helper)
    (call : Call r.out r.cap (view (h++prior++tail) old) helper)
    (nonwrap : r.out.toNat+r.cap.toNat ≤ 2^64) (srcBound : r.src.toNat+d.length ≤ 2^64)
    (fits : h.length+prior.length+tail.length ≤ r.cap.toNat)
    (apart : r.out.toNat+r.cap.toNat ≤ r.src.toNat ∨ r.src.toNat+d.length ≤ r.out.toNat)
    (source : ∀ i < d.length, old (r.src + BitVec.ofNat 64 i - r.out) = atByte d i)
    (sourceLoan : ∀ i < d.length, outside ((r.src.toNat:Int)+i) call.stack call.stackSize) :
    ∀ i < d.length, call.orig ((r.src.toNat:Int)+i) = atByte d i := by
  intro i hi
  let j := r.src + BitVec.ofNat 64 i - r.out
  have ix : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have addr : (r.out+j).toNat = r.src.toNat+i := by
    change (r.out + (r.src + BitVec.ofNat 64 i - r.out)).toNat = _
    rw [BitVec.add_comm r.out,BitVec.sub_add_cancel,BitVec.toNat_add_of_lt (by omega),ix]
  have far : r.cap.toNat ≤ j.toNat := by
    by_cases small : j.toNat < r.cap.toNat
    · have physical := (addWindow r.out j 0 r.cap.toNat (by omega)).mpr ⟨by omega, by omega⟩
      rw [addr] at physical;omega
    · omega
  have work := congrFun call.entered j
  simp only [observe,view,List.length_append,
    if_neg (show ¬j.toNat<h.length+prior.length+tail.length by omega),addr,Int.natCast_add,decide_eq_true (sourceLoan i hi),if_true] at work
  exact work.trans (source i hi)

theorem copyPhysicalEffect (r : Args) (h prior d tail : List Byte) (old : FrameSuccess.Mem) (helper)
    (call : Call r.out r.cap (view (h++prior++tail) old) helper)
    (sizes : prior.length=d.length) (fits : h.length+d.length ≤ r.cap.toNat)
    (nonwrap : r.out.toNat+r.cap.toNat ≤ 2^64)
    (input : ∀ i < d.length, call.orig ((r.src.toNat:Int)+i) = atByte d i)
    (check : call.result = crc (readInput r.src.toNat d.length call.orig))
    (bytes : Good call.orig call.final r.src.toNat ((r.out.toNat:Int)+h.length) d.length call.stack call.stackSize d.length) :
    helper (view (h++prior++tail) old) = (crc d,view (h++d++tail) old) := by
  rw [call.returned]
  apply copyCrcEffect r.out r.src.toNat h prior d tail old call.unseen _ call.orig call.final call.result sizes (by omega) call.entered
  · intro j lo hi;exact decide_eq_true <| call.loan j (by omega)
  · exact input
  · exact check
  · exact bytes.output
  · intro j live miss
    apply bytes.other _ _ (of_decide_eq_true live)
    unfold outside;omega

end Norito.Release.FrameSuccess
