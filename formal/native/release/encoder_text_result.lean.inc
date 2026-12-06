import TextWriter

namespace Norito.Release.EncoderText
open SpanHeap TextWriter MakotoPkg.m_encoder MakotoPkg.m_payload

def rows : Array Nat := #MACHINE_ROWS

def row (s : T_Writer) (ok : Bool) : Nat :=
  rows[((tag s.f_layout*2+s.f_failed.toNat)*2+s.f_compact_length.toNat)*2+ok.toNat]!

def writer (s : T_Writer) (bits : Nat) (next : Int) : T_Writer :=
  {s with f_pos := if bits%2=1 then next else s.f_pos,
          f_failed := decide (bits/2%2=1), f_compact_length := decide (bits/4%2=1)}

def called (bits : Nat) : Bool := decide (bits/8%2=1)

def signed (before after : T_Writer) (original out : List Int) : Prop :=
  sf_write_state before after original out SOURCE_LENGTH

theorem state (s : T_Writer) (original out : List Int) (next : Int) (ok : Bool)
    (effect : if ok then sf_wrote original out s.f_pos next else out = original) :
    let bits := row s ok
    signed s (writer s bits next) original (if called bits then out else original) ∧
    (called bits = !s.f_failed) := by
  obtain ⟨layout,align,pos,failed,marked,opened⟩ := s
  cases layout <;> cases failed <;> cases marked <;> cases ok <;>
    simp_all [signed,sf_write_state,writer,called,row,rows,tag]

theorem effectOfPost (original out : List Int) (atByte next : Int) (l : T_Layout)
    (obj : MakotoPkg.m_text.T_Text) (ok : Bool) (h : signedPost original out atByte next l obj ok) :
    if ok then sf_wrote original out atByte next else out=original := by
  cases ok
  · exact h.1
  · exact h.1.1.2

/-- The reached BL uses the original Text object and the private copy of the output descriptor. -/
theorem verified (heap : Heap) (dst cap pos src : W) (s : T_Writer) (cursor : s.f_pos=pos.toNat)
    (mapped : dst.toNat+cap.toNat < 2^64 ∧ src.toNat+65544 < 2^64)
    (separate : src.toNat+65544 ≤ dst.toNat ∨ dst.toNat+cap.toNat ≤ src.toNat) :
    let r := machine heap dst cap pos src (usedWord heap src) s.f_layout
    let bits := row s r.ok
    let after := if called bits then r.after else heap
    signed s (writer s bits r.next.toNat) (view heap dst cap) (view after dst cap) ∧
    (called bits = !s.f_failed) ∧
    (s.f_failed=true → after=heap) ∧
    (called bits=true → after=r.after ∧
      signedPost (view heap dst cap) (view after dst cap) pos.toNat r.next.toNat s.f_layout (value heap src) r.ok) := by
  let r := machine heap dst cap pos src (usedWord heap src) s.f_layout
  let bits := row s r.ok
  have h := (TextWriter.verified heap dst cap pos src s.f_layout mapped separate).1
  change signedPost _ (view r.after dst cap) _ r.next.toNat s.f_layout _ r.ok at h
  have mem := effectOfPost _ _ _ _ _ _ _ h
  rw [←cursor] at mem
  have table := state s _ _ _ _ mem
  change signed s (writer s bits r.next.toNat) _ (if called bits then view r.after dst cap else _) ∧ _ at table
  let after := if called bits then r.after else heap
  change signed s (writer s bits r.next.toNat) (view heap dst cap) (view after dst cap) ∧
    (called bits = !s.f_failed) ∧ (s.f_failed=true → after=heap) ∧
    (called bits=true → after=r.after ∧
      signedPost (view heap dst cap) (view after dst cap) pos.toNat r.next.toNat s.f_layout (value heap src) r.ok)
  refine ⟨?_,table.2,?_,?_⟩
  · by_cases take : called bits=true <;> simpa only [take,after,if_true,if_false] using table.1
  · intro failed
    have skip : called bits=false := by simpa [failed] using table.2
    simp [after,skip]
  · intro take
    simp only [after,take,if_true]
    exact ⟨True.intro,h⟩

#print axioms verified
open Lean in
run_cmd do
  for ax in ← collectAxioms ``verified do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.EncoderText
