import PreparedStart
import EncoderSealResult

namespace Norito.Release.PreparedSeal
open SpanHeap MakotoPkg.m_encoder MakotoPkg.m_payload

/-- Address the bytes produced by write_text through the word-sized pointers used by seal. -/
def address (h : Heap) : EncoderSealResult.Heap := fun p => h p.toNat

theorem sameBytes (h : Heap) (dst cap : W) (mapped : dst.toNat+cap.toNat<2^64) :
    EncoderSealResult.slice (address h) dst cap = view h dst cap := by
  apply List.ext_getElem
  · simp [EncoderSealResult.slice,view,Utf8Pack.source,Utf8Complete.memory]
  · intro i left right
    have inside : i < cap.toNat := by simpa [EncoderSealResult.slice] using left
    have fits : dst.toNat+i<2^64 := by omega
    simp [EncoderSealResult.slice,address,view,Utf8Pack.source,Utf8Complete.memory,
      BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]

def nextCursor (bits : Nat) (start written : W) : W := if bits%2=1 then written else start

def ready (dst cap schema schemaLen : W) : Prop :=
  SealWriterRefusal.valid dst schema cap schemaLen 0 = true

theorem readyLayout (dst cap schema schemaLen : W) (l : Fin 3) (ok : ready dst cap schema schemaLen) :
    SealWriterRefusal.valid dst schema cap schemaLen (BitVec.ofNat 64 l.val) = true := by
  have small : BitVec.ofNat 64 l.val ≤ (2 : W) := by
    change (BitVec.ofNat 64 l.val).toNat ≤ 2
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l.val < 2^64 by omega)]; omega
  simpa only [ready,SealWriterRefusal.valid,small,decide_true,Bool.true_and] using ok

theorem frameWords (dst cap schema sch n a arg : W) (h : EncoderSealResult.Heap)
    (fx : EncoderSealResult.Heap → EncoderSealResult.Heap)
    (valid : SealWriterRefusal.valid dst schema cap sch arg=true) :
    let r := EncoderSealResult.callee dst cap sch n a arg h fx
    (r.present,r.size) = if SealWriterRefusal.sealOK arg a cap sch 0 n then (1,n) else (0,0) := by
  have eq := SealWriterRefusal.outcome arg a cap dst schema 0 sch 0 n valid
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨_,present⟩,_⟩,size⟩ := eq
  dsimp only [EncoderSealResult.callee]
  rw [present,size]
  split <;> rfl

/-- Inspect the actual result registers after the final public call. A frame-level
    refusal preserves the bytes it received, including any preceding payload write. -/
theorem returned (s : T_Writer) (dst cap schema sch n a : W) (h : EncoderSealResult.Heap)
    (fx : EncoderSealResult.Heap → EncoderSealResult.Heap) (ok : ready dst cap schema sch) :
    let mode := SealDispatch.effective (EncoderSealResult.tag s.f_layout) s.f_compact_length
    let arg := BitVec.ofNat 64 mode.val
    ∃ e, SealDispatch.execute SealDispatch.raw ⟨EncoderSealResult.tag s.f_layout,s.f_failed,s.f_compact_length,
      EncoderSealResult.noField 18446744073709551615⟩ 30 SealDispatch.base {}=some e ∧
      let r := EncoderSealResult.finish dst cap sch n a h fx e
      (r.present,r.size)=(if !s.f_failed && SealWriterRefusal.sealOK arg a cap sch 0 n then (1,n) else (0,0)) ∧
      (r.present=0 → r.heap=h) := by
  dsimp only
  rw [SealDispatch.shape]
  have openValue : EncoderSealResult.noField 18446744073709551615 = true := by decide +kernel
  rw [openValue]
  cases failed : s.f_failed
  · simp only [Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,Bool.not_false,Bool.true_and]
    refine ⟨_,rfl,?_,?_⟩
    · exact frameWords _ _ schema _ _ _ _ _ _ (readyLayout _ _ _ _ _ ok)
    · have facts := EncoderSealResult.forwarded dst cap schema sch n a _ h fx
          (readyLayout _ _ _ _ (SealDispatch.effective (EncoderSealResult.tag s.f_layout) s.f_compact_length) ok)
      rcases facts with no|yes
      · exact fun _ => no.2.2
      · intro zero
        have impossible : (0 : BitVec 8)=1 := zero.symm.trans yes.1
        contradiction
  · exact ⟨.refused,rfl,by rfl,fun _ => rfl⟩

/-- Compose the three public library calls on the same output bytes, forwarding the
    written cursor, layout flags and alignment to the linked seal dispatcher. -/
theorem encode (h : Heap) (dst cap src a schema sch : W) (fx : EncoderSealResult.Heap → EncoderSealResult.Heap)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+65544<2^64)
    (separate : src.toNat+65544≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat)
    (schemaLoan : ready dst cap schema sch) :
    let first := EncoderStart.initialized .v_Compact 1 a
    let p := EncoderStart.cursor 1 a
    let r := TextWriter.machine h dst cap p src (TextWriter.usedWord h src) .v_Compact
    let bits := EncoderText.row first r.ok
    let written := EncoderText.writer first bits r.next.toNat
    let after := if EncoderText.called bits then r.after else h
    let n := nextCursor bits p r.next
    StartBits.native 1 a = (true,EncoderStart.record first) ∧
    EncoderStart.signed .v_Compact a.toNat first ∧
    EncoderText.signed first written (view h dst cap) (EncoderSealResult.slice (address after) dst cap) ∧
    (p≠0 → TextWriter.signedPost (view h dst cap) (EncoderSealResult.slice (address after) dst cap)
        p.toNat r.next.toNat .v_Compact (TextWriter.value h src) r.ok) ∧
    (p=0 ∨ r.ok=false → after=h ∧ written.f_failed=true) ∧
    EncoderSealResult.entryResult written dst cap sch n a 18446744073709551615 (address after) fx ∧
    (let mode := SealDispatch.effective (EncoderSealResult.tag written.f_layout) written.f_compact_length
     ∃ e, SealDispatch.execute SealDispatch.raw ⟨EncoderSealResult.tag written.f_layout,written.f_failed,
          written.f_compact_length,EncoderSealResult.noField 18446744073709551615⟩ 30 SealDispatch.base {}=some e ∧
       let result := EncoderSealResult.finish dst cap sch n a (address after) fx e
       (result.present,result.size)=(if !written.f_failed &&
         SealWriterRefusal.sealOK (BitVec.ofNat 64 mode.val) a cap sch 0 n then (1,n) else (0,0)) ∧
       (result.present=0 → result.heap=address after)) := by
  let first := EncoderStart.initialized .v_Compact 1 a
  let p := EncoderStart.cursor 1 a
  let r := TextWriter.machine h dst cap p src (TextWriter.usedWord h src) .v_Compact
  let bits := EncoderText.row first r.ok
  let written := EncoderText.writer first bits r.next.toNat
  let after := if EncoderText.called bits then r.after else h
  let n := nextCursor bits p r.next
  obtain ⟨bytes,started,wrote,skip,called⟩ := PreparedStart.writeText h dst cap src a mapped separate
  have wrote' : EncoderText.signed first written (view h dst cap) (view after dst cap) := wrote
  have pos : written.f_pos=n.toNat := by
    dsimp only [written,EncoderText.writer,n,nextCursor]
    split <;> rfl
  have rejected : p=0 ∨ r.ok=false → after=h ∧ written.f_failed=true := by
    intro bad
    have flags : written.f_failed=true := by
      let state (f : Bool) : T_Writer := ⟨.v_Compact,a.toNat,p.toNat,f,false,2^64-1⟩
      have row : ∀ (f ok : Bool), f=true ∨ ok=false →
          (EncoderText.writer (state f) (EncoderText.row (state f) ok) r.next.toNat).f_failed=true := by
        intro f ok bad
        cases f <;> cases ok <;> simp_all [EncoderText.writer,EncoderText.row,EncoderText.rows,state,TextWriter.tag]
      apply row (decide (p=0)) r.ok
      simpa only [decide_eq_true_eq] using bad
    refine ⟨?_,flags⟩
    rcases bad with z|no
    · exact skip z
    · have same := (TextWriter.verified h dst cap p src .v_Compact mapped separate).2.2.1 no
      dsimp only [after]
      split
      · exact same.2
      · rfl
  refine ⟨bytes,started,?_,?_,rejected,?_,returned written dst cap schema sch n a (address after) fx schemaLoan⟩
  · rw [sameBytes _ _ _ mapped.1]; exact wrote'
  · intro nz
    rw [sameBytes _ _ _ mapped.1]
    exact (called nz).2
  · exact EncoderSealResult.verified written dst cap schema sch n a 18446744073709551615 (address after) fx pos rfl
      (show (18446744073709551615 : Int) = ((18446744073709551615 : W).toNat : Int) by decide +kernel) (readyLayout _ _ _ _ _ schemaLoan)

SOURCE_RETURN

def sealOption (present : BitVec 8) (size : W) : Option W :=
  if present=0 then none else some size

theorem matchResult (present : BitVec 8) (size n : W) (accepted : Bool)
    (shape : (present,size) = if accepted then (1,n) else (0,0)) :
    sourceReturn (sealOption present size) = if accepted then n else 0 := by
  cases accepted <;> simp_all [sealOption,sourceReturn]

/-- Observe the scalar returned by the benchmark Core after matching the result of
    the same linked seal execution as the library composition. -/
theorem encodePrepared (h : Heap) (dst cap src a schema sch : W)
    (fx : EncoderSealResult.Heap → EncoderSealResult.Heap)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+65544<2^64)
    (separate : src.toNat+65544≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat)
    (schemaLoan : ready dst cap schema sch) :
    let first := EncoderStart.initialized .v_Compact 1 a
    let p := EncoderStart.cursor 1 a
    let r := TextWriter.machine h dst cap p src (TextWriter.usedWord h src) .v_Compact
    let bits := EncoderText.row first r.ok
    let written := EncoderText.writer first bits r.next.toNat
    let after := if EncoderText.called bits then r.after else h
    let n := nextCursor bits p r.next
    let mode := SealDispatch.effective (EncoderSealResult.tag written.f_layout) written.f_compact_length
    let accepted := !written.f_failed && SealWriterRefusal.sealOK (BitVec.ofNat 64 mode.val) a cap sch 0 n
    ∃ e, SealDispatch.execute SealDispatch.raw ⟨EncoderSealResult.tag written.f_layout,written.f_failed,
        written.f_compact_length,EncoderSealResult.noField 18446744073709551615⟩ 30 SealDispatch.base {}=some e ∧
      let result := EncoderSealResult.finish dst cap sch n a (address after) fx e
      (result.present,result.size) = (if accepted then (1,n) else (0,0)) ∧
      sourceReturn (sealOption result.present result.size) = (if accepted then n else 0) ∧
      (result.present=0 → result.heap=address after) := by
  obtain ⟨_,_,_,_,_,_,e,run,shape,same⟩ := encode h dst cap src a schema sch fx mapped separate schemaLoan
  exact ⟨e,run,shape,matchResult _ _ _ _ shape,same⟩

#print axioms encodePrepared
open Lean in
run_cmd do
  let start ← collectAxioms ``StartBits.allBytes
  let frameAxioms ← collectAxioms ``SealWriterRefusal.outcome
  for ax in ← collectAxioms ``encodePrepared do
    unless start.contains ax || frameAxioms.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected writer composition axiom {ax}"
end Norito.Release.PreparedSeal
