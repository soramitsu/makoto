import StringResults
namespace Norito.Release.EncoderString
open SpanHeap MakotoPkg.m_encoder MakotoPkg.m_payload
noncomputable section

def layout : T_Layout → Fin 3
  | .v_Fixed => 0
  | .v_Compact => 1
  | .v_Dense => 2

def rows : Array Nat := #MACHINE_ROWS

def row (s : T_Writer) (valid put : Bool) :=
  rows[(((layout s.f_layout).val*2+s.f_failed.toNat)*2*2*2 +
    s.f_compact_length.toNat*4+valid.toNat*2+put.toNat)]!

def bit (r n : Nat) := decide (r / 2^n % 2 = 1)

def writer (s : T_Writer) (r : Nat) (next : Int) : T_Writer :=
  {s with f_pos := if bit r 0 then next else s.f_pos,
          f_failed := bit r 1, f_compact_length := bit r 2}

def signed (before after : T_Writer) (old out : List Int) :=
  sf_write_state before after old out SOURCE_LENGTH

theorem calls (s : T_Writer) (v put : Bool) :
    bit (row s v put) 3=(!s.f_failed) ∧ bit (row s v put) 4=(!s.f_failed && v) := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  cases l <;> cases f <;> cases m <;> cases v <;> cases put <;> simp [bit,row,rows,layout]

theorem outcome (s : T_Writer) (v put : Bool) :
    let bits := row s v put
    let success := !s.f_failed && v && put
    bit bits 0=success ∧ bit bits 1=(!success) ∧
      bit bits 2=(s.f_compact_length || (success && decide (s.f_layout=.v_Compact))) := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  cases l <;> cases f <;> cases m <;> cases v <;> cases put <;> simp [bit,row,rows,layout]

/-- The row stores the unit return in its upper bits. -/
theorem unitReturn (s : T_Writer) (v put : Bool) : row s v put / 32 = 0 := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  cases l <;> cases f <;> cases m <;> cases v <;> cases put <;> simp [row,rows,layout]

theorem sticky (s : T_Writer) (v put : Bool) (p : Int) (failed : s.f_failed=true) :
    writer s (row s v put) p=s := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  change f=true at failed
  subst f
  cases l <;> cases m <;> cases v <;> cases put <;> simp [writer,bit,row,rows,layout]

private theorem state (s : T_Writer) (v put : Bool) (p : Int) (old out : List Int)
    (effect : if v && put then sf_wrote old out s.f_pos p else out=old) :
    signed s (writer s (row s v put) p) old (if bit (row s v put) 3 then out else old) := by
  obtain ⟨l,_,_,f,m,_⟩ := s
  cases l <;> cases f <;> cases m <;> cases v <;> cases put <;>
    simp_all [signed,sf_write_state,writer,bit,row,rows,layout]

private theorem effect (heap : Heap) (dst cap pos src n : W) (l : Fin 3) (put : SpanWriter.Reply) (v : Bool)
    (post : let r := StringWriter.selected heap put v
            StringSigned.writePost (view heap dst cap) (view r.after dst cap) (view heap src n)
              pos.toNat r.next.toNat (decide (l.val≠0)) r.ok) :
    let r := StringWriter.selected heap put v
    if v && put.ok then sf_wrote (view heap dst cap) (view r.after dst cap) pos.toNat r.next.toNat
    else view r.after dst cap=view heap dst cap := by
  cases v with
  | false => rfl
  | true =>
    simp only [StringWriter.selected,if_true,Bool.true_and] at post ⊢
    cases h : put.ok with
    | false => rw [h] at post;exact post.1
    | true => rw [h] at post;exact post.1.1

/-- A failed writer makes neither BL. Otherwise the first BL checks the complete source loan.
    The second BL receives the original cursor and both descriptors exactly when validation succeeds. -/
theorem verified (heap : Heap) (dst cap pos src n : W) (s : T_Writer) (cursor : s.f_pos=pos.toNat)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let xs := Utf8Complete.memory heap src n
    let l := layout s.f_layout
    let put := SpanWriter.machine heap dst cap pos src n (decide (l.val≠0))
    (∃ v, s.f_failed=false → Utf8Dispatch.Run xs 0 n.toNat v) ∧
    ∀ v, (s.f_failed=false → Utf8Dispatch.Run xs 0 n.toNat v) →
      let r := StringWriter.selected heap put v
      let bits := row s v put.ok
      let after := if bit bits 4 then put.after else heap
      let final := writer s bits r.next.toNat
      signed s final (view heap dst cap) (view after dst cap) ∧
      bit bits 3=(!s.f_failed) ∧ bit bits 4=(!s.f_failed && v) ∧
      (s.f_failed=true → after=heap ∧ final=s) ∧
      (s.f_failed=false → after=r.after ∧
        StringSigned.writePost (view heap dst cap) (view after dst cap) (view heap src n)
          pos.toNat r.next.toNat (decide (l.val≠0)) r.ok ∧
        (r.ok=false → r.next=0 ∧ after=heap) ∧
        ∀ p,(p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p) → after p=heap p) := by
  dsimp only
  let xs := Utf8Complete.memory heap src n
  let l := layout s.f_layout
  let put := SpanWriter.machine heap dst cap pos src n (decide (l.val≠0))
  obtain ⟨⟨v,valid⟩,payload⟩ := StringResults.writeString heap dst cap pos src n l mapped separate
  refine ⟨⟨v,fun _ => valid⟩,?_⟩
  intro valid run
  let r := StringWriter.selected heap put valid
  let bits := row s valid put.ok
  let after := if bit bits 4 then put.after else heap
  change signed s (writer s bits r.next.toNat) _ (view after dst cap) ∧
    bit bits 3=(!s.f_failed) ∧ bit bits 4=(!s.f_failed && valid) ∧
    (s.f_failed=true → after=heap ∧ writer s bits r.next.toNat=s) ∧
    (s.f_failed=false → after=r.after ∧
      StringSigned.writePost (view heap dst cap) (view after dst cap) (view heap src n)
        pos.toNat r.next.toNat (decide (l.val≠0)) r.ok ∧
      (r.ok=false → r.next=0 ∧ after=heap) ∧ ∀ p,(p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p) → after p=heap p)
  obtain ⟨test,copy⟩ := calls s valid put.ok
  change bit bits 3=_ at test
  change bit bits 4=_ at copy
  by_cases failed : s.f_failed=true
  ·
    have same : after=heap := by simp [after,copy,failed]
    have keep := sticky s valid put.ok r.next.toNat failed
    change writer s bits r.next.toNat=s at keep
    rw [keep,same]
    exact ⟨by simp [signed,sf_write_state,failed],test,copy,fun _ => ⟨rfl,rfl⟩,by simp [failed]⟩
  · have active : s.f_failed=false := by simpa using failed
    obtain ⟨_,_,post,failure,outside⟩ := payload valid (run active)
    change StringSigned.writePost _ (view r.after dst cap) (view heap src n) _ r.next.toNat _ r.ok at post
    have same : after=r.after := by cases valid <;> simp [after,copy,active,r,StringWriter.selected]
    have changed := effect heap dst cap pos src n l put valid post
    change (if valid && put.ok then sf_wrote _ (view r.after dst cap) (pos.toNat : Int) r.next.toNat
            else view r.after dst cap=_) at changed
    rw [←cursor] at changed
    have policy := state s valid put.ok r.next.toNat (view heap dst cap) (view r.after dst cap) changed
    change signed s (writer s bits r.next.toNat) _ (if bit bits 3 then _ else _) at policy
    simp only [test,active,Bool.not_false,if_true] at policy
    rw [same]
    exact ⟨policy,test,copy,by simp [active],fun _ => ⟨rfl,post,failure,outside⟩⟩

end
open Lean in
run_cmd do
  let utf ← collectAxioms ``Utf8Complete.validator
  for ax in ← collectAxioms ``verified do
    unless utf.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected encoder string axiom {ax}"
#print axioms verified
end Norito.Release.EncoderString
