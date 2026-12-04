import FrameSuccessMemory
import FrameSealAdmission
import FrameCopyAdmission
namespace Norito.Release.FrameSuccess
open Norito.Release Norito.Release.HeaderContract Norito.Release.FramePrimitives MakotoPkg.m_frame MakotoPkg.m_payload

/-- The addresses refer to the public writer's output and two immutable loans.
    The header receives reborrowed descriptors with these same pointers and extents. -/
structure Args where
  od : Word
  sd : Word
  out : Word
  schema : Word
  src : Word
  cap : Word
  sch : Word
  sl : Word
  n : Word
  align : Word
  packed : BitVec 128

def reg (l : T_Layout) := BitVec.ofNat 64 (HeaderWriter.tag l)
def start (r : Args) (l : T_Layout) := offsetValue ((reg l).setWidth 32) r.align
theorem regABI (l : T_Layout) : (reg l).setWidth 32 = layout l := by cases l <;> rfl
theorem regNat (l : T_Layout) : (reg l).toNat = HeaderWriter.tag l := by cases l <;> rfl

theorem offsetABI (r : Args) (l : T_Layout) : sf_offset l r.align.toNat = (start r l).toNat := by
  have v : (reg l).setWidth 32 < (3 : BitVec 32) := by cases l <;> decide
  have := (linkedPayloadStart l (reg l) r.align (regABI l)).2
  have ok := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (offsetCorrect (reg l) r.align v)).2
  rw [← this,ok]; rfl

def writeHeader (r : Args) (l : T_Layout) (size : Word) :=
  headerRun r.od r.sd r.out r.schema r.packed r.cap (reg l) (start r l) size

def sealRun (r : Args) (l : T_Layout) (helper : Mem → Word × Mem) (old : Mem) :=
  execute (FrameSealActions.run r.out r.schema r.src r.cap r.sch r.sl r.n r.align (reg l))
    (writeHeader r l (r.n-start r l)) (wordRun r.cap) helper old

def copyRun (r : Args) (l : T_Layout) (helper : Mem → Word × Mem) (old : Mem) :=
  execute (FrameCopyActions.run r.out r.schema r.src r.cap r.sch r.sl r.n r.align (reg l))
    (writeHeader r l r.n) (wordRun r.cap) helper old

private theorem emptyRun (head : Mem → Mem) (word : Word → Mem → Mem) (helper : Mem → Word × Mem) (m : Mem) :
    execute 1 head word helper m = word 0 (head m) := rfl

private theorem sealWithCrc (head : Mem → Mem) (word : Word → Mem → Mem) (helper : Mem → Word × Mem) (m : Mem) :
    execute 2 head word helper m = word (helper m).1 (head (helper m).2) := rfl

private theorem copyWithCrc (head : Mem → Mem) (word : Word → Mem → Mem) (helper : Mem → Word × Mem) (m : Mem) :
    execute 3 head word helper m = word (helper (head m)).1 (helper (head m)).2 := rfl

theorem sealSuccess (r : Args) (l : T_Layout) (pre d tail ys : List Byte) (old : Mem) (helper : Mem → Word × Mem)
    (abi : SealWriterRefusal.valid r.out r.schema r.cap r.sch (reg l) = true)
    (accepted : SealWriterRefusal.sealOK (reg l) r.align r.cap r.sch r.sl r.n = true)
    (cursor : (start r l).toNat = pre.length) (used : r.n.toNat = pre.length+d.length)
    (schemaLen : r.sch.toNat = ys.length)
    (schema : ∀ i < 16, HeaderWriter.atSchema r.packed i = atByte ys i)
    (callee : d ≠ [] → helper (view (pre++d++tail) old) = (crc d,view (pre++d++tail) old)) :
    let post := completed pre d tail ys l (r.n-start r l)
    sealRun r l helper (view (pre++d++tail) old) = view post old ∧
    (SealWriterRefusal.observed r.out r.cap r.sch r.n r.align (reg l)).2.1 = 1 ∧
    sealSome (asSource (pre++d++tail)) (asSource post) (asSource ys) l r.align.toNat r.n.toNat
      (SealWriterRefusal.returned r.cap r.sch r.n r.align (reg l)).toNat := by
  let size := r.n-start r l
  have guard := (HeaderWriter.sealGuard l (reg l) r.align r.cap r.sch r.sl r.n (regABI l)).mp accepted
  have prop := guard
  unfold sf_fits at prop
  have off : sf_offset l r.align.toNat = (pre.length:Int) := (offsetABI r l).trans (by rw [cursor])
  rw [off] at prop
  have enough : 40 ≤ pre.length := by omega
  have fit : pre.length ≤ r.cap.toNat := by omega
  have yl : ys.length = 16 := by omega
  have small : d.length ≤ 67108864 := by omega
  have sub : (start r l) ≤ r.n := by change (start r l).toNat ≤ r.n.toNat;omega
  have sz : size.toNat = d.length := by change (r.n-start r l).toNat = _; rw [BitVec.toNat_sub_of_le sub]; omega
  have dom := FrameSealAdmission.header r.od r.sd r.out r.schema r.src r.cap r.sch r.sl r.n r.align (reg l) r.packed abi accepted
  have head := linkedHeader r.od r.sd r.out r.schema r.packed r.cap (reg l) (start r l) size pre (d++tail) ys l old enough cursor (regNat l) schema dom
  have word := linkedWord r.cap (crc d) (HeaderWriter.output pre ys l pre.length size) (d++tail) old (by simpa) (by simpa)
  have route := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (FrameSealActions.route r.out r.schema r.src r.cap r.sch r.sl r.n r.align (reg l) abi)).2
  rw [accepted] at route
  have zero : size = 0 ↔ d = [] := by
    constructor
    · intro z;rw [z] at sz; exact List.length_eq_zero_iff.mp sz.symm
    · rintro rfl; exact BitVec.eq_of_toNat_eq sz
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold sealRun; rw [route]
    change execute (if size = 0 then 1 else 2) _ _ _ _ = _
    by_cases empty : d = []
    · have z := zero.mpr empty
      have checksum : crc d = 0 := by rw [empty];rfl
      rw [if_pos z,emptyRun]
      change wordRun r.cap 0 (headerRun _ _ _ _ _ _ _ _ size _) = _
      rw [List.append_assoc,head,← checksum,word]; simp only [completed,List.append_assoc,size]
    · have nz := mt zero.mp empty
      have step := callee empty
      simp only [List.append_assoc] at step
      rw [if_neg nz,sealWithCrc,List.append_assoc,step]
      change wordRun r.cap (crc d) (headerRun _ _ _ _ _ _ _ _ size _) = _
      rw [head,word]; simp only [completed,List.append_assoc,size]
  · exact ((HeaderWriter.sealResult l (reg l) r.align r.cap r.out r.schema r.src r.sch r.sl r.n (regABI l) abi).2.1 guard).1
  · have result := ((HeaderWriter.sealResult l (reg l) r.align r.cap r.out r.schema r.src r.sch r.sl r.n (regABI l) abi).2.1 guard).2.2
    rw [result,used]; apply sealPost <;> first | assumption | have cap := r.cap.isLt; omega

theorem copySuccess (r : Args) (l : T_Layout) (pre prior d tail ys rest : List Byte) (old : Mem) (helper : Mem → Word × Mem)
    (abi : CopyWriterRefusal.valid r.out r.schema r.src r.cap r.sch r.sl (reg l) = true)
    (accepted : CopyWriterRefusal.writeOK (reg l) r.align r.cap r.sch r.sl r.n = true)
    (cursor : (start r l).toNat = pre.length) (size : r.n.toNat = d.length)
    (filled : prior.length = d.length) (schemaLen : r.sch.toNat = ys.length)
    (schema : ∀ i < 16, HeaderWriter.atSchema r.packed i = atByte ys i)
    (callee : d ≠ [] → let h := HeaderWriter.output pre ys l pre.length r.n
      helper (view (h++prior++tail) old) = (crc d,view (h++d++tail) old)) :
    let post := completed pre d tail ys l r.n
    copyRun r l helper (view (pre++prior++tail) old) = view post old ∧
    (CopyWriterRefusal.observed r.out r.src r.cap r.sch r.sl r.n r.align (reg l)).2.1 = 1 ∧
    copySome (asSource (pre++prior++tail)) (asSource post) (asSource ys) (asSource (d++rest)) l r.align.toNat r.n.toNat
      (CopyWriterRefusal.returned r.out r.src r.cap r.sch r.sl r.n r.align (reg l)).toNat := by
  have guard := (HeaderWriter.copyGuard l (reg l) r.align r.cap r.sch r.sl r.n (regABI l)).mp accepted
  have prop := guard.2
  unfold sf_fits at prop
  have off : sf_offset l r.align.toNat = (pre.length:Int) := (offsetABI r l).trans (by rw [cursor])
  rw [off] at prop
  have enough : 40 ≤ pre.length := by omega
  have fit : pre.length ≤ r.cap.toNat := by omega
  have yl : ys.length = 16 := by omega
  have small : d.length ≤ 67108864 := by omega
  have dom := FrameCopyAdmission.header r.od r.sd r.out r.schema r.src r.cap r.sch r.sl r.n r.align (reg l) r.packed abi accepted
  have head := linkedHeader r.od r.sd r.out r.schema r.packed r.cap (reg l) (start r l) r.n pre (prior++tail) ys l old enough cursor (regNat l) schema dom
  have word := linkedWord r.cap (crc d) (HeaderWriter.output pre ys l pre.length r.n) (d++tail) old (by simpa) (by simpa)
  have route := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (FrameCopyActions.route r.out r.schema r.src r.cap r.sch r.sl r.n r.align (reg l) abi)).2
  rw [accepted] at route
  have zero : r.n = 0 ↔ d = [] := by
    constructor
    · intro z;rw [z] at size; exact List.length_eq_zero_iff.mp size.symm
    · rintro rfl; exact BitVec.eq_of_toNat_eq size
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold copyRun; rw [route]; change execute (if r.n = 0 then 1 else 3) _ _ _ _ = _
    by_cases empty : d = []
    · have z := zero.mpr empty
      have noPrior : prior = [] := List.length_eq_zero_iff.mp (by rw [filled,empty];rfl)
      have same : prior = d := noPrior.trans empty.symm
      have checksum : crc d = 0 := by rw [empty];rfl
      rw [if_pos z,emptyRun,writeHeader,List.append_assoc,head,same,← checksum,word]; simp only [completed,List.append_assoc]
    · have step := callee empty
      dsimp only at step
      simp only [List.append_assoc] at step
      rw [if_neg (mt zero.mp empty),copyWithCrc,writeHeader,List.append_assoc,head,step,word]; simp only [completed,List.append_assoc]
  · exact ((HeaderWriter.copyResult l (reg l) r.align r.cap r.out r.schema r.src r.sch r.sl r.n (regABI l) abi).2.1 guard).1
  · have result := ((HeaderWriter.copyResult l (reg l) r.align r.cap r.out r.schema r.src r.sch r.sl r.n (regABI l) abi).2.1 guard).2.2
    rw [result,off,size]; exact_mod_cast copyPost pre prior d tail ys rest l r.align.toNat r.n enough yl size filled small (by have cap := r.cap.isLt;omega) off
end Norito.Release.FrameSuccess
open Lean in
run_cmd do
  let mut allowed := #[`propext,`Classical.choice,`Quot.sound]
  for dep in #[`SealWriterRefusal.outcome,`CopyWriterRefusal.outcome,`FrameSealActions.route,`FrameCopyActions.route,
      `FrameSealAdmission.header,`FrameCopyAdmission.header,`FrameWordRange.normal,`HeaderSlotPadded.checked,
      `HeaderSlotPlain.checked,`HeaderStoreWordBits.assembled,`HeaderWordStore.normal,`WrittenPadded.nativeByte,
      `WrittenPlain.nativeByte,`Norito.Release.FramePrimitives.offsetCorrect] do
    for ax in ← collectAxioms dep do allowed := allowed.push ax
  for entry in #[`Norito.Release.FrameSuccess.sealSuccess,`Norito.Release.FrameSuccess.copySuccess] do
    for ax in ← collectAxioms entry do
      unless allowed.contains ax do throwError "unexpected frame writer axiom {ax}"
