import HeaderWriterClauses
import FrameWordSource
import audit.Norito.Crc64Contract
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
namespace Norito.Release.FrameSuccess
open Norito.Release.HeaderContract MakotoPkg.m_frame MakotoPkg.m_payload
open Norito.Release
def crc (bs : List Byte) : Word := ~~~(bs.foldl Makoto.Crc64Fold.byteUpdate (~~~(0 : Word)))

def completed (pre data tail schema : List Byte) (l : T_Layout) (n : Word) : List Byte :=
  FrameWordSource.output (HeaderWriter.output pre schema l pre.length n) 31 (crc data) ++ data ++ tail

theorem lens (xs : List Byte) : Makoto.Seq.len (asSource xs) = (xs.length : Int) := by simp [Makoto.Seq.len,asSource]

theorem appendLeft (xs ys : List Byte) (i : Nat) (h : i < xs.length) :
    atByte (xs++ys) i = atByte xs i := by
  simp [atByte,List.getD_eq_getElem?_getD,h,List.getElem?_append]
theorem appendRight (xs ys : List Byte) (i : Nat) :
    atByte (xs++ys) (xs.length+i) = atByte ys i := by
  simp [atByte,List.getD_eq_getElem?_getD,List.getElem?_append,show ¬xs.length+i<xs.length by omega]

theorem checksumSpan (p d t : List Byte) : sf_checksum (asSource (p++d++t)) p.length (p.length+d.length : Nat) =
    ((crc d).toNat : Int) := Norito.Crc64Contract.checksum_correct p d t

private theorem wordCong (f g : Nat → Byte) (off n : Nat) (eq : ∀ j < n, f (off+j) = g (off+j)) :
    word f off n = word g off n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,word,ih (fun j hj => eq j (by omega)),eq n (by omega)]

/-- Transfer the signed header predicates into the final caller buffer. The CRC slot may change. -/
theorem headerTransfer (old post schema : List Byte) (l : T_Layout) (s : Nat) (n : Word)
    (fit : 40 ≤ s ∧ s ≤ old.length ∧ s ≤ post.length)
    (same : ∀ i < s, i < 31 ∨ 39 ≤ i → atByte post i = atByte old i)
    (meta0 : sf_metadata (asSource old) (asSource schema))
    (dec0 : sf_declared (asSource old) = l) (size0 : sf_word (asSource old) 23 8 = n.toNat)
    (pad0 : sf_padded (asSource old) s) :
    sf_metadata (asSource post) (asSource schema) ∧ sf_declared (asSource post) = l ∧
    sf_word (asSource post) 23 8 = n.toNat ∧ sf_padded (asSource post) s := by
  have gets (k : Int) (lo : 0 ≤ k) (hi : k < s) (ok : k < 31 ∨ 39 ≤ k) :
      Makoto.Seq.get (asSource post) k = Makoto.Seq.get (asSource old) k := by
    rw [← Int.toNat_of_nonneg lo,atByte_source,atByte_source,same _ (by omega) (by omega)]
  have sz : sf_word (asSource post) 23 8 = sf_word (asSource old) 23 8 := by
    have p := word_source post 23 8 (by decide) (by omega);have o := word_source old 23 8 (by decide) (by omega)
    change sf_word (asSource post) 23 8 = _ at p;change sf_word (asSource old) 23 8 = _ at o
    rw [p,o,wordCong (atByte post) (atByte old) 23 8 (fun _ _ => same _ (by omega) (by omega))]
  have magic0 := meta0
  unfold sf_metadata sf_bounded_metadata sf_magic at magic0 ⊢
  FIELD_GETS
  have sch : (∀ i : Int, 0 ≤ i ∧ i < 16 → Makoto.Seq.get (asSource post) (6+i) = Makoto.Seq.get (asSource schema) i) := by
    intro i hh; rw [gets _ (by omega) (by omega) (by omega)]; exact magic0.1.2 i hh
  have metaOK : Makoto.Seq.len (asSource post) ≥ 40 := by rw [lens];omega
  have dec : sf_declared (asSource post) = l := by unfold sf_declared at dec0 ⊢; rwa [k5,k39]
  have pad : sf_padded (asSource post) s := by
    refine ⟨⟨by omega,by rw [lens];omega⟩,?_⟩
    intro i hh; rw [gets _ (by omega) (by omega) (by omega)];exact pad0.2 i hh
  refine ⟨?_,dec,sz.trans size0,pad⟩
  simp only [FIELD_LIST,sz,sch,metaOK,true_and,and_true] at *
  grind

theorem completedParts (pre data tail schema : List Byte) (l : T_Layout) (n : Word)
    (header : 40 ≤ pre.length) (schemaLen : schema.length = 16) (nABI : n.toNat = data.length)
    (small : data.length ≤ 67108864) (cap : pre.length < 2^64) :
    let result := completed pre data tail schema l n
    sf_metadata (asSource result) (asSource schema) ∧ sf_declared (asSource result) = l ∧
    sf_word (asSource result) 23 8 = n.toNat ∧ sf_padded (asSource result) pre.length ∧
    sf_word (asSource result) 31 8 = (crc data).toNat ∧
    sf_checksum (asSource result) pre.length (pre.length+data.length : Nat) = (crc data).toNat ∧
    (∀ j < 8, atByte result (23+j) = (n >>> (j*8)).setWidth 8) ∧
    (∀ j < 8, atByte result (31+j) = ((crc data) >>> (j*8)).setWidth 8) := by
  let h := HeaderWriter.output pre schema l pre.length n
  let checksum := FrameWordSource.output h 31 (crc data)
  let result := checksum ++ data ++ tail
  have hl : h.length = pre.length := by simp [h]
  have cl : checksum.length = pre.length := by simp [checksum,FrameWordSource.output,hl]
  have rlen : result.length = pre.length + data.length + tail.length := by simp [result,cl,Nat.add_assoc]
  have atHead (i : Nat) (ok : i < pre.length) : atByte result i = atByte checksum i := by
    unfold result;rw [List.append_assoc,appendLeft _ _ _ (by omega)]
  have keep (i : Nat) (hi : i < pre.length) (outside : i<31 ∨ 39≤i) : atByte result i = atByte h i := by
    rw [atHead _ hi,FrameWordSource.outputAt _ _ _ _ (by omega),FrameWordSource.effect,if_neg (by omega)]
  have hdr := HeaderWriter.sourcePost pre schema l pre.length n ⟨header,Nat.le_refl _⟩ schemaLen (by omega) cap
  obtain ⟨metadata,decl,sz,pad,bytes,_⟩ := hdr
  obtain ⟨m,lfast,ns,pa⟩ := headerTransfer h result schema l pre.length n ⟨header,by omega,by omega⟩ keep metadata decl sz pad
  have field (j : Nat) (hj : j < 8) : atByte result (31+j) = ((crc data) >>> (j*8)).setWidth 8 := by
    rw [atHead _ (by omega),FrameWordSource.outputAt _ _ _ _ (by omega),FrameWordSource.effect,if_pos (by omega),Nat.add_sub_cancel_left]
  have read := word_source result 31 8 (by decide) (by omega)
  change sf_word (asSource result) 31 8 = _ at read
  have checksumRead : sf_word (asSource result) 31 8 = (crc data).toNat := by
    rw [read]
    let g := fun i => atByte result (31+(i-23))
    have moved (k : Nat) : word (atByte result) 31 k = word g 23 k := by
      induction k with
      | zero => rfl
      | succ k ih => simp [word,g,ih]
    have b := HeaderStoreWordBits.assembled (crc data) g (fun j hj => by simpa [g] using field j hj)
    rw [moved,b]
  have chk := checksumSpan checksum data tail
  rw [cl] at chk
  exact ⟨m,lfast,ns,pa,checksumRead,chk,fun j hj => (keep _ (by omega) (by omega)).trans (bytes j hj),field⟩
end Norito.Release.FrameSuccess
