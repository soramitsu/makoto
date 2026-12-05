import TextRows
import SpanWriter
set_option maxRecDepth 8192
namespace Norito.Release.TextWriter
open SpanHeap MakotoPkg.m_payload MakotoPkg.m_text Makoto.Seq

SIGNED_POST

def tag : T_Layout → Nat
  | .v_Fixed => 0
  | .v_Compact => 1
  | .v_Dense => 2

def usedWord (heap : Heap) (src : W) : W :=
  let b := fun i : Nat => heap (src.toNat+65536+i)
  b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0

def value (heap : Heap) (src : W) : T_Text := ⟨view heap src 65535,(usedWord heap src).toNat⟩

def accepts (pos lim n w : W) :=
  n.toNat / 65536 = 0 ∧ pos ≤ lim ∧ w ≤ lim-pos ∧ n ≤ (lim-pos)-w

instance : Decidable (accepts pos lim n w) := by unfold accepts; infer_instance

theorem admit (pos lim n w : W) : accepts pos lim n w ↔
    n.toNat ≤ 65535 ∧ pos.toNat+w.toNat+n.toNat ≤ lim.toNat := by
  unfold accepts
  by_cases a : pos ≤ lim
  · have start : pos.toNat ≤ lim.toNat := a
    have free := BitVec.toNat_sub_of_le a
    by_cases b : w ≤ lim-pos
    · have room : w.toNat ≤ (lim-pos).toNat := b
      have rest := BitVec.toNat_sub_of_le b
      simp only [a,b,true_and]
      change n.toNat / 65536 = 0 ∧ n.toNat ≤ ((lim-pos)-w).toNat ↔ _
      omega
    · have over : ¬w.toNat ≤ (lim-pos).toNat := b
      simp only [b,false_and,and_false,false_iff]
      omega
  · have outside : ¬pos.toNat ≤ lim.toNat := a
    simp only [a,false_and,and_false,false_iff]
    omega

def machine (heap : Heap) (dst cap pos src size : W) (l : T_Layout) : SpanWriter.Reply :=
  let w := TextRows.modeWidth (tag l) size.toNat
  if accepts pos cap size (BitVec.ofNat 64 w) then
    ⟨true,BitVec.ofNat 64 (pos.toNat+w+size.toNat),write heap (dst.toNat+pos.toNat) src.toNat w size.toNat
      (TextRows.nativeByte (tag l) size.toNat)⟩
  else ⟨false,0,heap⟩

theorem bytesFromObject (heap : Heap) (src size : W) (small : size.toNat ≤ 65535) :
    subrange (view heap src 65535) 0 size.toNat = view heap src size := by
  have lenCap : len (view heap src 65535) = 65535 := size_eq
  have sliced := len_subrange (view heap src 65535) (a:=0) (b:=size.toNat) (by decide) (by omega) (by omega)
  apply Makoto.Seq.ext (by rw [sliced,SpanHeap.size];omega)
  intro i lo hi
  rw [sliced] at hi
  rw [get_subrange _ (by decide) lo (by omega),Int.zero_add,←Int.toNat_of_nonneg lo,
      observed heap src 65535 i.toNat (by change i.toNat<65535; omega),
      observed heap src size i.toNat (by omega)]
where
  size_eq : len (view heap src 65535) = 65535 := by rw [SpanHeap.size]; rfl

theorem sameWrites (heap : Heap) (dst src w n : Nat) (a b : Nat → Byte)
    (same : ∀ j<w, a j = b j) : write heap dst src w n a = write heap dst src w n b := by
  have pref : put heap dst w a = put heap dst w b := by
    funext p
    unfold put
    split
    · exact same _ (by omega)
    · rfl
  simp only [write,pref]

theorem rejected (out : List Int) (off : Int) (layout : T_Layout) (obj : T_Text)
    (width : Int) (w : (if layout=.v_Fixed then 8 else sf_groups obj.f_used) = width)
    (bad : obj.f_used > len obj.f_bytes ∨ off+width+obj.f_used > len out) :
    signedPost out out off 0 layout obj false := by
  change out=out ∧ (obj.f_used > len obj.f_bytes ∨
    off + (if layout=.v_Fixed then 8 else sf_groups obj.f_used)+obj.f_used > len out)
  rw [w]
  exact ⟨rfl,bad⟩

/-- The object pointer supplies both the 65,535-byte backing slice and its aligned used word. -/
theorem verified (heap : Heap) (dst cap pos src : W) (l : T_Layout)
    (mapped : dst.toNat+cap.toNat < 2^64 ∧ src.toNat+65544 < 2^64)
    (separate : src.toNat+65544 ≤ dst.toNat ∨ dst.toNat+cap.toNat ≤ src.toNat) :
    let n := usedWord heap src
    let r := machine heap dst cap pos src n l
    signedPost (view heap dst cap) (view r.after dst cap) pos.toNat r.next.toNat l (value heap src) r.ok ∧
    (r.ok = true ↔ n.toNat ≤ 65535 ∧ pos.toNat+TextRows.modeWidth (tag l) n.toNat+n.toNat ≤ cap.toNat) ∧
    (r.ok = false → r.next = 0 ∧ r.after = heap) ∧
    (r.ok = true → TextRows.reached (tag l) n.toNat pos.toNat cap.toNat dst.toNat src.toNat) ∧
    (∀ p, p < dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat ≤ p → r.after p = heap p) := by
  dsimp only
  let n := usedWord heap src
  let w := TextRows.modeWidth (tag l) n.toNat
  let c := tag l != 0
  have layout : c = decide (l ≠ .v_Fixed) := by cases l <;> rfl
  have width : w=SpanRows.machineWidth c n.toNat := TextRows.sameWidth ..
  have posWidth : 0<w := by
    rw [width,SpanRows.width]; cases c <;> simp [SpanPrefix.width,SpanPrefix.groups_pos]
  have rep : (BitVec.ofNat 64 w).toNat = w := Nat.mod_eq_of_lt (by rw [width];exact SpanWriter.widthFits c n.toNat n.isLt)
  have accepted := admit pos cap n (BitVec.ofNat 64 w)
  rw [rep] at accepted
  have sourceWidth : (w : Int) = (if l = .v_Fixed then 8 else sf_groups n.toNat) := by
    rw [width,SpanRows.width,SpanPrefix.groups_source,layout]
    cases l <;> simp [SpanPrefix.width]
  have capBytes : len (view heap src 65535) = 65535 := by rw [SpanHeap.size];rfl
  unfold machine
  dsimp only
  split
  · rename_i yes
    obtain ⟨small,fit⟩ := accepted.mp yes
    have canonical := TextRows.admitted (tag l) n.toNat pos.toNat cap.toNat dst.toNat src.toNat
      (by omega) fit ⟨mapped.1,by omega⟩ (by omega)
    have sum : (BitVec.ofNat 64 (pos.toNat+w+n.toNat)).toNat=pos.toNat+w+n.toNat := Nat.mod_eq_of_lt (by omega)
    let after := write heap (dst.toNat+pos.toNat) src.toNat w n.toNat (TextRows.nativeByte (tag l) n.toNat)
    change signedPost _ (view after dst cap) _ (BitVec.ofNat 64 (pos.toNat+w+n.toNat)).toNat l _ true ∧
      (true=true ↔ _) ∧ (true=false → _) ∧ (true=true → _) ∧ ∀ p, _ ∨ dst.toNat+_ ≤ p → after p=heap p
    rw [sum]
    refine ⟨?_,⟨fun _ => ⟨small,fit⟩,fun _ => rfl⟩,by simp,fun _ => canonical.1,?_⟩
    · have span := (SpanWriter.verified heap dst cap pos src n c ⟨mapped.1,by omega⟩ (by omega)).1
      have passes : SpanWriter.admits cap pos (BitVec.ofNat 64 (SpanRows.machineWidth c n.toNat)) n := by
        apply (SpanWriter.admission ..).mpr
        rw [←width,rep]; exact fit
      have cells : after = write heap (dst.toNat+pos.toNat) src.toNat w n.toNat (SpanRows.byte c n.toNat) :=
        sameWrites _ _ _ _ _ _ _ canonical.2
      unfold SpanWriter.machine at span
      dsimp only at span
      rw [if_pos passes] at span
      simp only [SpanWriter.signedPost,if_true,←width,sum] at span
      obtain ⟨wrote,encoded⟩ := span
      unfold sf_bytes_after_prefix at encoded
      rw [SpanHeap.size] at encoded
      obtain ⟨⟨_,headOk⟩,copied⟩ := encoded
      change (((((_ ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ∧ _
      dsimp only [value]
      change ((((((pos.toNat : Int) < (pos.toNat+w+n.toNat : Nat) ∧ ((pos.toNat+w+n.toNat : Nat) : Int) ≤ len (view after dst cap)) ∧
        (n.toNat : Int) < ((pos.toNat+w+n.toNat : Nat) : Int)-pos.toNat) ∧ (n.toNat : Int) ≤ len (view heap src 65535)) ∧ _) ∧ _) ∧ _
      rw [capBytes,SpanHeap.size]
      refine ⟨⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,?_⟩,?_⟩,?_⟩
      · simpa only [cells] using wrote
      · simpa only [cells,←layout] using headOk
      · rw [bytesFromObject heap src n small,cells];exact copied
    · intro i outside;apply beyond;omega
  · rename_i no
    have bad := mt accepted.mpr no
    change signedPost _ _ _ _ l _ false ∧ (false=true ↔ _) ∧ _
    refine ⟨?_,⟨by simp,fun h => False.elim (bad h)⟩,by simp⟩
    apply rejected (width := (w : Int))
    · exact sourceWidth.symm
    · dsimp only [value]
      rw [capBytes,SpanHeap.size]
      change ((n.toNat : Int) > 65535) ∨ (pos.toNat : Int) + (w : Int) + (n.toNat : Int) > (cap.toNat : Int)
      omega

#print axioms verified
open Lean in
run_cmd do
  for ax in ← collectAxioms ``verified do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.TextWriter
