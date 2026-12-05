import FrameSuccessCalls
import CrcCopyResult

namespace Norito.Release.FrameSuccess
open Norito.Release Norito.Release.HeaderContract Norito.Release.CrcCopy MakotoPkg.m_frame MakotoPkg.m_payload

theorem nativeInput (m : Heap) (p : Int) (n : Nat) :
    CrcCopyResult.bytes m p n = readInput p n m := by
  apply List.ext_getElem
  · simp [CrcCopyResult.bytes,readInput]
  · intro i a b;simp [CrcCopyResult.bytes,readInput]

/-- The physical helper entry is the payload within the same caller buffer.
    A successful empty-payload run reaches the word writer without a CRC call. -/
theorem sealNative (r : Args) (l : T_Layout) (pre d tail ys : List Byte) (old : FrameSuccess.Mem) (helper)
    (abi : SealWriterRefusal.valid r.out r.schema r.cap r.sch (reg l) = true)
    (accepted : SealWriterRefusal.sealOK (reg l) r.align r.cap r.sch r.sl r.n = true)
    (cursor : (start r l).toNat = pre.length) (used : r.n.toNat = pre.length+d.length)
    (schemaLen : r.sch.toNat = ys.length)
    (schema : ∀ i < 16, HeaderWriter.atSchema r.packed i = atByte ys i)
    (capacity : (pre++d++tail).length = r.cap.toNat)
    (positive : d ≠ [] → ∃ call : Call r.out r.cap (view (pre++d++tail) old) helper,
      let src := (r.out.toNat:Int)+pre.length
      (src+d.length ≤ call.stack ∨ call.stack+call.stackSize ≤ src) ∧
      CrcCopyResult.Run call.orig src none d.length call.stack call.stackSize call.result call.final) :
    let post := completed pre d tail ys l (r.n-start r l)
    sealRun r l helper (view (pre++d++tail) old) = view post old ∧
    (SealWriterRefusal.observed r.out r.cap r.sch r.n r.align (reg l)).2.1 = 1 ∧
    sealSome (asSource (pre++d++tail)) (asSource post) (asSource ys) l r.align.toNat r.n.toNat
      (SealWriterRefusal.returned r.cap r.sch r.n r.align (reg l)).toNat := by
  apply sealSuccess r l pre d tail ys old helper abi accepted cursor used schemaLen schema
  intro nonempty
  obtain ⟨call,stack,trace⟩ := positive nonempty
  obtain ⟨ret,memory⟩ := CrcCopyResult.returned trace stack (by simp)
  rw [nativeInput] at ret
  simp only [List.length_append] at capacity
  have nonwrap := sealLoanBound r l abi
  exact sealPhysicalEffect r pre d tail old helper call (by omega) (by omega) ret memory

/-- At the physical CRC call the native header is already present. The checksum
    and every copied byte are derived from the original disjoint source loan. -/
theorem copyNative (r : Args) (l : T_Layout) (pre prior d tail ys rest : List Byte) (old : FrameSuccess.Mem) (helper)
    (abi : CopyWriterRefusal.valid r.out r.schema r.src r.cap r.sch r.sl (reg l) = true)
    (accepted : CopyWriterRefusal.writeOK (reg l) r.align r.cap r.sch r.sl r.n = true)
    (cursor : (start r l).toNat = pre.length) (size : r.n.toNat = d.length)
    (filled : prior.length = d.length) (schemaLen : r.sch.toNat = ys.length)
    (schema : ∀ i < 16, HeaderWriter.atSchema r.packed i = atByte ys i)
    (capacity : (pre++prior++tail).length = r.cap.toNat)
    (source : ∀ i < d.length, old (r.src+BitVec.ofNat 64 i-r.out) = atByte d i)
    (positive : d ≠ [] → let h := HeaderWriter.output pre ys l pre.length r.n
      ∃ call : Call r.out r.cap (view (h++prior++tail) old) helper,
      ((r.src.toNat:Int)+d.length ≤ call.stack ∨ call.stack+call.stackSize ≤ (r.src.toNat:Int)) ∧
      CrcCopyResult.Run call.orig r.src.toNat (some ((r.out.toNat:Int)+h.length)) d.length
        call.stack call.stackSize call.result call.final) :
    let post := completed pre d tail ys l r.n
    copyRun r l helper (view (pre++prior++tail) old) = view post old ∧
    (CopyWriterRefusal.observed r.out r.src r.cap r.sch r.sl r.n r.align (reg l)).2.1 = 1 ∧
    copySome (asSource (pre++prior++tail)) (asSource post) (asSource ys) (asSource (d++rest)) l r.align.toNat r.n.toNat
      (CopyWriterRefusal.returned r.out r.src r.cap r.sch r.sl r.n r.align (reg l)).toNat := by
  apply copySuccess r l pre prior d tail ys rest old helper abi accepted cursor size filled schemaLen schema
  intro nonempty
  let h := HeaderWriter.output pre ys l pre.length r.n
  have len : h.length = pre.length := by simp [h]
  simp only [List.length_append] at capacity
  obtain ⟨call,stack,trace⟩ := positive nonempty
  have positiveSize : 0 < r.n.toNat := by rw [size]; exact List.length_pos_iff.mpr nonempty
  obtain ⟨nonwrap,sourceBound,apart⟩ := copyLoanBounds r l abi accepted positiveSize
  rw [size] at sourceBound apart
  have inLoan := copyInput r h prior d tail old helper call (by omega) (by omega) (by omega) apart source (by
    intro i hi;unfold outside;omega)
  have bounds : ∀ dst, some ((r.out.toNat:Int)+h.length) = some dst →
       (r.src.toNat:Int)+d.length ≤ dst ∨ dst+d.length ≤ (r.src.toNat:Int) := by
    intro dst eq;cases eq;omega
  obtain ⟨ret,memory⟩ := CrcCopyResult.returned trace stack bounds
  rw [nativeInput] at ret
  exact copyPhysicalEffect r h prior d tail old helper call filled (by omega) (by omega) inLoan ret memory

#print axioms sealNative
#print axioms copyNative
end Norito.Release.FrameSuccess
open Lean in
run_cmd do
  let mut allowed := #[`propext,`Classical.choice,`Quot.sound]
  for ax in ← collectAxioms `CrcCopyResult.returned do
    unless allowed.contains ax do throwError "unexpected CRC execution axiom {ax}"
  for dep in #[`Norito.Release.FrameSuccess.sealSuccess,`Norito.Release.FrameSuccess.copySuccess] do
    for ax in ← collectAxioms dep do allowed := allowed.push ax
  for entry in #[`Norito.Release.FrameSuccess.sealNative,`Norito.Release.FrameSuccess.copyNative] do
    for ax in ← collectAxioms entry do
      unless allowed.contains ax do throwError "unexpected physical frame writer axiom {ax}"
