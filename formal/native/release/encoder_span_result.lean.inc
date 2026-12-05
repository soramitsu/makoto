import SpanCaller

namespace Norito.Release.EncoderSpan
open SpanHeap MakotoPkg.m_encoder MakotoPkg.m_payload

def layout : T_Layout → Fin 3
  | .v_Fixed => 0
  | .v_Compact => 1
  | .v_Dense => 2

def rows : Array Nat := #MACHINE_ROWS

def row (bytes : Bool) (s : T_Writer) (ok : Bool) :=
  rows[(((bytes.toNat*3+(layout s.f_layout).val)*2+s.f_failed.toNat)*2+
    s.f_compact_length.toNat)*2+ok.toNat]!

MACHINE_PROOF

theorem executed (bytes : Bool) (s : T_Writer) (ok : Bool) :
    Machine.run bytes (layout s.f_layout) s.f_failed s.f_compact_length ok = some (row bytes s ok) :=
  Machine.rowsMatch ..

def bit (v n : Nat) := decide (v / 2^n % 2 = 1)

def writer (s : T_Writer) (bits : Nat) (next : Int) : T_Writer :=
  {s with f_pos := if bit bits 0 then next else s.f_pos,
          f_failed := bit bits 1, f_compact_length := bit bits 2}

def signed (bytes : Bool) (s t : T_Writer) (old out : List Int) :=
  sf_write_state s t old out (if bytes then BYTES_LENGTH else FIELD_LENGTH)

theorem outcome (bytes : Bool) (s : T_Writer) (ok : Bool) :
    let bits := row bytes s ok
    let success := !s.f_failed && ok
    bit bits 0=success ∧ bit bits 1=(!success) ∧
    bit bits 2=(s.f_compact_length || (success && !bytes && decide (s.f_layout=.v_Compact))) ∧
    bit bits 3=(!s.f_failed) ∧
    bit bits 4=(!s.f_failed && SpanCaller.mode bytes (layout s.f_layout)) ∧ bits/32=0 := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  cases bytes <;> cases l <;> cases f <;> cases m <;> cases ok <;> simp [bit,row,rows,layout] <;> decide

theorem sticky (bytes : Bool) (s : T_Writer) (ok : Bool) (p : Int) (h : s.f_failed=true) :
    writer s (row bytes s ok) p=s := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  change f=true at h
  subst f
  cases bytes <;> cases l <;> cases m <;> cases ok <;> simp [writer,bit,row,rows,layout]

private theorem state (bytes : Bool) (s : T_Writer) (ok : Bool) (p : Int) (old out : List Int)
    (effect : if ok then sf_wrote old out s.f_pos p else out=old) :
    let bits := row bytes s ok
    signed bytes s (writer s bits p) old (if bit bits 3 then out else old) := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  cases bytes <;> cases l <;> cases f <;> cases m <;> cases ok <;>
    simp_all [signed,sf_write_state,writer,bit,row,rows,layout]

private theorem effect (bytes ok : Bool) (l : T_Layout) (old out src : List Int) (pos p : Int)
    (h : (if bytes then SpanCaller.write_bytes else SpanCaller.write_field) old out src pos p l ok) :
    if ok then sf_wrote old out pos p else out=old := by
  cases bytes <;> cases ok <;> exact h.1

/-- Compose each reached span call with its heap result. The row describes the physical
    cursor, flags, call mode and unit return, including the sticky and capacity failures. -/
theorem verified (bytes : Bool) (heap : Heap) (dst cap pos src n : W) (s : T_Writer)
    (cursor : s.f_pos=pos.toNat)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let l := layout s.f_layout
    let m := SpanCaller.mode bytes l
    let r := SpanWriter.machine heap dst cap pos src n m
    let bits := row bytes s r.ok
    let after := if bit bits 3 then r.after else heap
    let final := writer s bits r.next.toNat
    Machine.run bytes l s.f_failed s.f_compact_length r.ok=some bits ∧
    signed bytes s final (view heap dst cap) (view after dst cap) ∧
    bit bits 3=(!s.f_failed) ∧ bit bits 4=(!s.f_failed && m) ∧ bits/32=0 ∧
    (s.f_failed=true → final=s ∧ after=heap) ∧
    (s.f_failed=false →
      (if bytes then SpanCaller.write_bytes else SpanCaller.write_field)
        (view heap dst cap) (view after dst cap) (view heap src n) pos.toNat r.next.toNat s.f_layout r.ok ∧
      (r.ok=true ↔ pos.toNat+SpanRows.machineWidth m n.toNat+n.toNat≤cap.toNat) ∧
      (r.ok=false → r.next=0 ∧ after=heap) ∧
      ∀ p, p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p → after p=heap p) := by
  dsimp only
  let l := layout s.f_layout
  let m := SpanCaller.mode bytes l
  let r := SpanWriter.machine heap dst cap pos src n m
  let bits := row bytes s r.ok
  let after := if bit bits 3 then r.after else heap
  obtain ⟨_,post,room,fail,outside⟩ := SpanCaller.verified bytes l heap dst cap pos src n mapped separate
  have source : SpanCaller.sourceLayout l=s.f_layout := by cases h : s.f_layout <;> simp [l,h,layout,SpanCaller.sourceLayout]
  rw [source] at post
  change (if bytes then SpanCaller.write_bytes else SpanCaller.write_field) _
    (view r.after dst cap) _ _ r.next.toNat s.f_layout r.ok at post
  have changed := effect _ _ _ _ _ _ _ _ post
  rw [←cursor] at changed
  have signedState := state bytes s r.ok r.next.toNat _ _ changed
  obtain ⟨_,_,_,called,mode,unit⟩ := outcome bytes s r.ok
  change bit bits 3 = _ at called
  refine ⟨executed bytes s r.ok,?_⟩
  change signed bytes s (writer s bits r.next.toNat) _ (view after dst cap) ∧
    bit bits 3=(!s.f_failed) ∧ bit bits 4=(!s.f_failed && m) ∧ bits/32=0 ∧
    (s.f_failed=true → writer s bits r.next.toNat=s ∧ after=heap) ∧
    (s.f_failed=false →
      (if bytes then SpanCaller.write_bytes else SpanCaller.write_field)
        (view heap dst cap) (view after dst cap) (view heap src n) pos.toNat r.next.toNat s.f_layout r.ok ∧
      (r.ok=true ↔ pos.toNat+SpanRows.machineWidth m n.toNat+n.toNat≤cap.toNat) ∧
      (r.ok=false → r.next=0 ∧ after=heap) ∧
      ∀ p, p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p → after p=heap p)
  change signed bytes s (writer s bits r.next.toNat) _ (if bit bits 3 then _ else _) at signedState
  refine ⟨?_,called,mode,unit,?_,?_⟩
  · cases hb : bit bits 3 <;> simpa only [after,hb,if_false,if_true,Bool.false_eq_true] using signedState
  · intro h
    exact ⟨sticky _ _ _ _ h, by simp [after,called,h]⟩
  · intro h
    have same : after=r.after := by simp [after,called,h]
    rw [same]
    exact ⟨post,room,fail,outside⟩

open Lean in
run_cmd do
  for th in [``verified,``outcome,``sticky] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected encoder span axiom {ax}"
#print axioms verified
end Norito.Release.EncoderSpan
