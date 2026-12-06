import SpanPath
import SpanHeap

namespace Norito.Release.SpanWriter
open SpanHeap
open Makoto.Seq MakotoPkg.m_payload

SIGNED_POST

structure Reply where
  ok : Bool
  next : W
  after : Heap

theorem widthFits (c : Bool) (n : Nat) (small : n < 2^64) : SpanRows.machineWidth c n < 2^64 := by
  have bound (v : Nat) : SpanPrefix.groups v ≤ max 1 v := by
    induction v using Nat.strongRecOn with
    | ind v ih =>
      rw [SpanPrefix.groups]
      split
      · omega
      · have rest := ih (v/128) (by omega)
        omega
  rw [SpanRows.width]
  cases c
  · change 8 < 2^64; decide
  · change SpanPrefix.groups n < 2^64
    have := bound n
    omega

/-- Both CCMPs use NZCV=2 when the incoming HS condition fails. LS is false in that state. -/
def admits (cap pos width n : W) : Prop :=
  (pos ≤ cap ∧ width ≤ cap-pos) ∧ (width+pos ≤ cap ∧ n ≤ cap-(width+pos))

instance : Decidable (admits cap pos width n) := by unfold admits; infer_instance

theorem admission (cap pos width n : W) :
    admits cap pos width n ↔ pos.toNat+width.toNat+n.toNat ≤ cap.toNat := by
  unfold admits
  by_cases start : pos ≤ cap
  · have startNat : pos.toNat ≤ cap.toNat := start
    have diff := BitVec.toNat_sub_of_le start
    by_cases fits : width ≤ cap-pos
    · have room : width.toNat ≤ (cap-pos).toNat := fits
      have small := cap.isLt
      have add := BitVec.toNat_add_of_lt (x := width) (y := pos) (by omega)
      have next : width+pos ≤ cap := by change (width+pos).toNat ≤ cap.toNat; omega
      have rest := BitVec.toNat_sub_of_le next
      simp only [start,fits,next,true_and]
      change n.toNat ≤ (cap-(width+pos)).toNat ↔ _
      omega
    · have large : ¬width.toNat ≤ (cap-pos).toNat := fits
      simp only [fits,and_false,false_and,false_iff]
      omega
  · have outside : ¬pos.toNat ≤ cap.toNat := start
    simp only [start,false_and,false_iff]
    omega

def machine (heap : Heap) (dst cap pos src n : W) (compact : Bool) : Reply :=
  let width := SpanRows.machineWidth compact n.toNat
  if admits cap pos (BitVec.ofNat 64 width) n then
    ⟨true,BitVec.ofNat 64 (pos.toNat+width+n.toNat),
     write heap (dst.toNat+pos.toNat) src.toNat width n.toNat (SpanRows.byte compact n.toNat)⟩
  else ⟨false,0,heap⟩

theorem verified (heap : Heap) (dst cap pos src n : W) (compact : Bool)
    (mapped : dst.toNat+cap.toNat < 2^64 ∧ src.toNat+n.toNat < 2^64)
    (separate : src.toNat+n.toNat ≤ dst.toNat ∨ dst.toNat+cap.toNat ≤ src.toNat) :
    let r := machine heap dst cap pos src n compact
    signedPost (view heap dst cap) (view r.after dst cap) (view heap src n) pos.toNat r.next.toNat compact r.ok ∧
    (r.ok = true ↔ pos.toNat+SpanRows.machineWidth compact n.toNat+n.toNat ≤ cap.toNat) ∧
    (r.ok = false → r.next = 0 ∧ r.after = heap) ∧
    (r.ok = true → SpanPath.reached dst.toNat cap.toNat pos.toNat src.toNat n.toNat compact) ∧
    (∀ p : Nat, p < dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat ≤ p → r.after p = heap p) := by
  dsimp only
  let w := SpanRows.machineWidth compact n.toNat
  let bytes := SpanRows.byte compact n.toNat
  let mem := write heap (dst.toNat+pos.toNat) src.toNat w n.toNat bytes
  have widthWord : (BitVec.ofNat 64 w).toNat = w := Nat.mod_eq_of_lt (widthFits compact n.toNat n.isLt)
  have predicate := admission cap pos (BitVec.ofNat 64 w) n
  rw [widthWord] at predicate
  have sz : sf_field_size compact (len (view heap src n)) = (n.toNat+w : Nat) := by
    rw [size]
    cases compact <;> simp [sf_field_size,w,SpanRows.width,SpanPrefix.width,SpanPrefix.groups_source]
  unfold machine
  dsimp only
  split
  · rename_i fits
    have room : pos.toNat+w+n.toNat ≤ cap.toNat := predicate.mp fits
    have last : (BitVec.ofNat 64 (pos.toNat+w+n.toNat)).toNat = pos.toNat+w+n.toNat :=
      Nat.mod_eq_of_lt (by omega)
    change signedPost _ (view mem dst cap) _ _ (BitVec.ofNat 64 (pos.toNat+w+n.toNat)).toNat compact true ∧
      (true = true ↔ pos.toNat+w+n.toNat ≤ cap.toNat) ∧
      (true = false → _) ∧ (true = true → _) ∧ ∀ p, p < dst.toNat+pos.toNat ∨ dst.toNat+_ ≤ p → mem p = heap p
    rw [last]
    refine ⟨?_,⟨fun _ => room,fun _ => rfl⟩,by simp,fun _ => SpanPath.admitted _ _ _ _ _ _ n.isLt room mapped separate,?_⟩
    · change sf_wrote _ _ _ _ ∧ sf_bytes_after_prefix _ _ _ _ _
      refine ⟨preserved heap dst cap _ _ _ _ _ room,?_⟩
      unfold sf_bytes_after_prefix
      rw [size,size]
      have cut : ((pos.toNat+w+n.toNat : Nat) : Int)-n.toNat = (pos.toNat+w : Nat) := by omega
      rw [cut]
      refine ⟨⟨⟨by omega,by omega,by omega,by omega⟩,?_⟩,copied _ _ _ _ _ _ _ _ room separate⟩
      rw [show w=SpanPrefix.width compact n.toNat from SpanRows.width ..]
      apply SpanPrefix.sourcePrefix _ _ _ _ n.isLt (Utf8Pack.bounded _)
      · change _ ≤ (Utf8Pack.source _).length
        simpa [Utf8Pack.source,Utf8Complete.memory,←SpanRows.width] using (show pos.toNat+w ≤ cap.toNat by omega)
      · intro j lim
        change j < SpanPrefix.width compact n.toNat at lim
        rw [←SpanRows.width] at lim
        have idx : pos.toNat+j < cap.toNat := by change j < w at lim; omega
        change get (view mem dst cap) ((pos.toNat+j : Nat) : Int) = _
        rw [observed mem dst cap _ idx]
        change ((write heap _ _ w _ bytes (dst.toNat+(pos.toNat+j))).toNat : Int) = _
        rw [←Nat.add_assoc,headByte lim]
        exact congrArg (fun b : Nat => (b : Int)) (SpanRows.exactByte compact n.toNat j n.isLt lim)
    · intro p outside
      apply beyond
      omega
  · rename_i failed
    change signedPost _ _ _ _ _ compact false ∧ (false=true ↔ pos.toNat+w+n.toNat ≤ cap.toNat) ∧ _
    have short : cap.toNat < pos.toNat+w+n.toNat := by
      exact Nat.lt_of_not_ge (mt predicate.mpr failed)
    refine ⟨?_,by simp [Nat.not_le_of_lt short],by simp⟩
    change view heap dst cap = _ ∧ _ > _
    rw [sz,size]
    exact ⟨rfl,by omega⟩

#print axioms verified
open Lean in
run_cmd do
  for ax in ← collectAxioms ``verified do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.SpanWriter
