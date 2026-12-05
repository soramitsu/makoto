import StartBits
import EncoderText
namespace Norito.Release.EncoderStart
open SpanHeap MakotoPkg.m_encoder MakotoPkg.m_payload StartOffset

SIGNED_START

def cursor (arg a : W) : W := offsetValue (arg.setWidth 32) a

def initialized (l : T_Layout) (arg a : W) : T_Writer :=
  let p := cursor arg a
  ⟨l,a.toNat,p.toNat,decide (p=0),false,18446744073709551615⟩

/-- The ABI record includes the four padding bytes after layout and six after the flags. -/
def record (w : T_Writer) : BitVec 320 :=
  (BitVec.ofInt 64 w.f_open) ++ (0 : BitVec 48) ++ (if w.f_compact_length then (1 : BitVec 8) else 0) ++
  (if w.f_failed then (1 : BitVec 8) else 0) ++ (BitVec.ofInt 64 w.f_pos) ++ (BitVec.ofInt 64 w.f_alignment) ++
  ((layout w.f_layout).setWidth 64)

theorem start (l : T_Layout) (arg a : W) (abi : arg.setWidth 32=layout l) :
    let state := initialized l arg a
    StartBits.native arg a = (true,record state) ∧ signed l a.toNat state := by
  have domain : arg.setWidth 32<(3 : BitVec 32) := by rw [abi]; cases l <;> decide
  have eq := StartBits.allBytes arg a domain
  change (_ && (_ || _))=true at eq
  obtain ⟨⟨ok,bytes⟩,range⟩ := (Bool.and_eq_true_iff.mp eq).imp_left Bool.and_eq_true_iff.mp
  rw [beq_iff_eq] at bytes
  have pos : ((cursor arg a).toNat : Int) = MakotoPkg.m_frame.sf_offset l a.toNat := by
    simp only [cursor,abi,offsetSource]
  have cutoff : cursor arg a=0 ∨ (40 : W)≤cursor arg a := by
    simpa only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using range
  have nonzero : (cursor arg a).toNat=0 ↔ cursor arg a=0 := by
    constructor
    · intro z; exact BitVec.eq_of_toNat_eq z
    · intro z; rw [z]; rfl
  dsimp only
  constructor
  · apply Prod.ext ok
    rw [bytes]
    simp [StartBits.packed,record,initialized,cursor,abi]
  · simp only [initialized,signed]
    refine ⟨⟨trivial,trivial⟩,pos,?_,?_,by decide⟩
    · simp only [Int.natCast_eq_zero,nonzero]
    · rcases cutoff with zero|big
      · left; rw [zero]; rfl
      · right; change 40 ≤ ((cursor arg a).toNat : Int)
        change BitVec.toNat (40 : W) ≤ (cursor arg a).toNat at big
        exact_mod_cast big

theorem writeText (h : Heap) (dst cap src : W) (l : T_Layout) (arg alignment : W)
    (abi : arg.setWidth 32=layout l)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+65544<2^64)
    (separate : src.toNat+65544≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let initial := initialized l arg alignment
    let p := cursor arg alignment
    let r := TextWriter.machine h dst cap p src (TextWriter.usedWord h src) l
    let bits := EncoderText.row initial r.ok
    let after := if EncoderText.called bits then r.after else h
    StartBits.native arg alignment = (true,record initial) ∧ signed l alignment.toNat initial ∧
    EncoderText.signed initial (EncoderText.writer initial bits r.next.toNat) (view h dst cap) (view after dst cap) ∧
    (EncoderText.called bits = decide (p ≠ 0)) ∧
    (p=0 → after=h) ∧
    (p≠0 → after=r.after ∧ TextWriter.signedPost (view h dst cap) (view after dst cap) p.toNat r.next.toNat l
        (TextWriter.value h src) r.ok) := by
  let state := initialized l arg alignment
  let p := cursor arg alignment
  have hstart := start l arg alignment abi
  have call := EncoderText.verified h dst cap p src state rfl mapped separate
  dsimp only at hstart call ⊢
  obtain ⟨post,did,skip,success⟩ := call
  refine ⟨hstart.1,hstart.2,post,?_,?_,?_⟩
  · simpa [state,initialized,p] using did
  · intro z; apply skip; simpa [state,initialized,p] using z
  · intro nz;apply success
    rw [did]
    simpa [state,initialized,p] using nz

#print axioms start
#print axioms writeText
open Lean in
run_cmd do
  let bits ← collectAxioms ``StartBits.allBytes
  for th in [``start,``writeText] do
    for ax in ← collectAxioms th do
      unless bits.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected public encoder initializer axiom {ax}"
end Norito.Release.EncoderStart
