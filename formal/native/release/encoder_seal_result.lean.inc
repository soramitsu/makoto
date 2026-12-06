import SealDispatch
import SealWriterRefusal
import MakotoPkg.Defs

namespace Norito.Release.EncoderSealResult
open MakotoPkg.m_encoder MakotoPkg.m_payload SealDispatch

abbrev W := BitVec 64
abbrev Heap := W → BitVec 8

def slice (h : Heap) (out cap : W) : List Int :=
  (List.range cap.toNat).map fun i => ((h (out+BitVec.ofNat 64 i)).toNat : Int)

@[simp] theorem sliceLen (h : Heap) (out cap : W) : Makoto.Seq.len (slice h out cap) = (cap.toNat : Int) := by
  simp [slice,Makoto.Seq.len]

SIGNED_POST

def tag : T_Layout → Fin 3
  | .v_Fixed => 0
  | .v_Compact => 1
  | .v_Dense => 2

def noField (openWord : W) := openWord + 1 == 0

theorem noFieldValue (v : W) : noField v = decide ((v.toNat : Int) = 2^64-1) := by
  have zero : v+1=0 ↔ v=(18446744073709551615 : W) := by bv_omega
  apply Bool.eq_iff_iff.mpr
  simp only [noField,beq_iff_eq,zero,decide_eq_true_eq]
  constructor
  · rintro rfl; decide +kernel
  · intro h; apply BitVec.eq_of_toNat_eq
    change v.toNat = 18446744073709551615
    omega

structure Reply where
  present : BitVec 8
  size : W
  heap : Heap

def answer (r : Reply) : Option Int := if r.present=0 then none else some r.size.toNat

def callee (out cap sch n align arg : W) (old : Heap) (effects : Heap → Heap) : Reply :=
  let r := SealWriterRefusal.observed out cap sch n align arg
  ⟨r.2.1,SealWriterRefusal.returned cap sch n align arg,if r.2.2 then effects old else old⟩

def finish (out cap sch n align : W) (old : Heap) (effects : Heap → Heap) : Exit → Reply
  | .refused => ⟨0,0,old⟩
  | .forwarded t => callee out cap sch n align (BitVec.ofNat 64 t) old effects

theorem forwarded (out cap schema sch n align arg : W) (old : Heap) (effects : Heap → Heap)
    (abi : SealWriterRefusal.valid out schema cap sch arg = true) :
    let r := callee out cap sch n align arg old effects
    (r.present=0 ∧ r.size=0 ∧ r.heap=old) ∨
    (r.present=1 ∧ r.size=n ∧ 40≤n.toNat ∧ n.toNat≤cap.toNat) := by
  have eq := SealWriterRefusal.outcome arg align cap out schema 0 sch 0 n abi
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨_,tagged⟩,calls⟩,returned⟩ := eq
  dsimp only [callee]
  by_cases ok : SealWriterRefusal.sealOK arg align cap sch 0 n = true
  · right
    simp only [ok,if_true] at tagged returned
    unfold SealWriterRefusal.sealOK at ok
    simp only [decide_eq_true_eq] at ok
    obtain ⟨_,floor,le,top,_⟩ := ok
    exact ⟨tagged,returned,Nat.le_trans floor le,top⟩
  · left
    have no := Bool.eq_false_iff.mpr ok
    simp only [no,Bool.false_eq_true,if_false] at tagged returned calls
    exact ⟨tagged,returned,by simp only [calls,Bool.false_eq_true,if_false]⟩

/-- The frame writer may apply any caller effects on success. The encoder's signed contract
    constrains its size there and preserves every caller byte on either refusal path. -/
def entryResult (s : T_Writer) (out cap sch n align openWord : W) (old : Heap)
    (effects : Heap → Heap) : Prop :=
    ∃ e, execute raw ⟨tag s.f_layout,s.f_failed,s.f_compact_length,noField openWord⟩ 30 base {} = some e ∧
      let r := finish out cap sch n align old effects e
      signedPost s (slice old out cap) (slice r.heap out cap) (answer r) ∧
      (r.present=0 → r.heap=old ∧ r.size=0) ∧
      (r.present≠0 → r.present=1 ∧ (r.size.toNat:Int)=s.f_pos ∧ align.toNat=s.f_alignment)

theorem verified (s : T_Writer) (out cap schema sch n align openWord : W) (old : Heap) (effects : Heap → Heap)
    (position : s.f_pos=n.toNat) (alignment : s.f_alignment=align.toNat) (opened : s.f_open=openWord.toNat)
    (abi : SealWriterRefusal.valid out schema cap sch
      (BitVec.ofNat 64 (effective (tag s.f_layout) s.f_compact_length).val)=true) :
    entryResult s out cap sch n align openWord old effects := by
  unfold entryResult
  rw [shape,noFieldValue,←opened]
  split
  · exact ⟨.refused,rfl,⟨⟨fun _ => rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,fun np => (np rfl).elim⟩⟩
  · rename_i allowed
    have clean : s.f_failed=false ∧ s.f_open=(2^64-1 : Int) := by simpa using allowed
    refine ⟨_,rfl,?_⟩
    dsimp only [finish]
    obtain h|h := forwarded out cap schema sch n align _ old effects abi
    · obtain ⟨noneTag,zero,same⟩ := h
      simp [answer,noneTag,same,zero,signedPost]
    · obtain ⟨someTag,ret,lower,upper⟩ := h
      simp [answer,someTag,ret,signedPost,clean.1,clean.2,position,alignment,sliceLen]
      omega

def word32 (h : Heap) (p : W) : BitVec 32 :=
  h (p+3) ++ h (p+2) ++ h (p+1) ++ h p

def word64 (h : Heap) (p : W) : W := word32 h (p+4) ++ word32 h p

def readLayout (word : BitVec 32) : T_Layout :=
  if word=0 then .v_Fixed else if word=1 then .v_Compact else .v_Dense

def readWriter (heap : Heap) (ptr : W) : T_Writer :=
  ⟨readLayout (word32 heap ptr),(word64 heap (ptr+8)).toNat,(word64 heap (ptr+16)).toNat,
   heap (ptr+24) != 0,heap (ptr+25) != 0,(word64 heap (ptr+32)).toNat⟩

theorem layoutTag (word : BitVec 32) (typed : word.toNat<3) :
    (tag (readLayout word)).val=word.toNat := by
  have h : word=0 ∨ word=1 ∨ word=2 := by bv_omega
  rcases h with h|h|h <;> subst word <;> rfl

/-- The caller supplies only three pointers. Read both slice descriptors and every Writer field
    used by the linked instructions from the same initial heap. -/
theorem fromMemory (old : Heap) (writer outDesc schemaDesc : W) (effects : Heap → Heap)
    (typed : (word32 old writer).toNat<3)
    (abi : let s := readWriter old writer
      SealWriterRefusal.valid (word64 old outDesc) (word64 old schemaDesc)
        (word64 old (outDesc+8)) (word64 old (schemaDesc+8))
        (BitVec.ofNat 64 (effective (tag s.f_layout) s.f_compact_length).val)=true) :
    let s := readWriter old writer
    (tag s.f_layout).val=(word32 old writer).toNat ∧
    entryResult s (word64 old outDesc) (word64 old (outDesc+8)) (word64 old (schemaDesc+8))
      (word64 old (writer+16)) (word64 old (writer+8)) (word64 old (writer+32)) old effects :=
  ⟨layoutTag _ typed,verified _ _ _ (word64 old schemaDesc) _ _ _ _ _ _ rfl rfl rfl abi⟩

#print axioms fromMemory
open Lean in
run_cmd do
  let sat ← collectAxioms ``SealWriterRefusal.outcome
  for ax in ← collectAxioms ``fromMemory do
    unless sat.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.EncoderSealResult
