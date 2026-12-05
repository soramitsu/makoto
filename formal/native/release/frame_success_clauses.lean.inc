import FrameSuccessParts
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace Norito.Release.FrameSuccess
open Norito.Release Norito.Release.HeaderContract MakotoPkg.m_frame MakotoPkg.m_payload
SIGNED_SOME

def finalHeader (pre ys : List Byte) (l : T_Layout) (n check : Word) :=
  FrameWordSource.output (HeaderWriter.output pre ys l pre.length n) 31 check

@[simp] theorem finalHeaderLen (p y : List Byte) (l : T_Layout) (n check : Word) :
    (finalHeader p y l n check).length = p.length := by simp [finalHeader,FrameWordSource.output]

theorem wrotePrefix (pre q tail : List Byte) (eq : q.length = pre.length) :
    sf_wrote (asSource (pre++tail)) (asSource (q++tail)) 0 pre.length := by
  unfold sf_wrote;rw [lens,lens];simp only [List.length_append,eq]
  refine ⟨⟨⟨by omega,by omega,by omega⟩,by trivial⟩,?_⟩
  intro i ⟨lo,hi⟩ outside
  let idx := i.toNat-pre.length
  have ix : i.toNat = pre.length+idx := by dsimp [idx];omega
  rw [← Int.toNat_of_nonneg lo,atByte_source,atByte_source,ix,← eq,appendRight,eq,appendRight]

theorem byteRule (res : List Byte) (off : Nat) (n : Word)
    (parts : ∀ j < 8, atByte res (off+j) = (n >>> (j*8)).setWidth 8) :
    ∀ i : Int, 0 ≤ i ∧ i < 8 → Makoto.Seq.get (asSource res) (off+i) = (n.toNat / Makoto.pow2 (i*8)) % 256 := by
  intro i ⟨lo,hi⟩
  rw [← Int.toNat_of_nonneg lo,show (off : Int)+i.toNat = ((off+i.toNat : Nat) : Int) by omega,atByte_source,parts _ (by omega)]
  have exp : (max i 0 * 8).toNat = i.toNat * 8 := by omega
  simp [exp,Makoto.pow2,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Int.natCast_emod,Int.natCast_ediv,Int.natCast_pow]

theorem shared (pre d tail ys : List Byte) (l : T_Layout) (a : Int) (n : Word)
    (hs : 40 ≤ pre.length) (yl : ys.length = 16) (sz : n.toNat = d.length)
    (limit : d.length ≤ 67108864) (cap : pre.length < 2^64) (offset : sf_offset l a = pre.length) :
    let r := completed pre d tail ys l n
    sf_valid (asSource r) (pre.length+d.length : Nat) (asSource ys) a ∧
    sf_declared (asSource r) = l ∧
    (∀ i : Int, 0 ≤ i ∧ i<8 → Makoto.Seq.get (asSource r) (23+i) = (n.toNat / Makoto.pow2 (i*8))%256) ∧
    (∀ i : Int, 0 ≤ i ∧ i<8 → Makoto.Seq.get (asSource r) (31+i) = ((crc d).toNat / Makoto.pow2 (i*8))%256) := by
  obtain ⟨m,decl,szF,pad,stamp,chk,sizeBytes,crcBytes⟩ := completedParts pre d tail ys l n hs yl sz limit cap
  let r := completed pre d tail ys l n
  have len : r.length = pre.length + d.length + tail.length := by simp [r,completed,FrameWordSource.output,Nat.add_assoc]
  refine ⟨?_,decl,byteRule _ 23 n sizeBytes,byteRule _ 31 (crc d) crcBytes⟩
  change sf_valid (asSource r) _ _ a
  unfold sf_valid
  rw [lens,len]
  change sf_declared (asSource r) = l at decl
  rw [decl,offset,szF,stamp,chk]
  exact ⟨by intro bad;rcases bad with bad|bad;rcases bad with bad|bad <;> omega;exact bad m,
         fun _ => ⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,pad⟩,rfl⟩⟩

theorem sealPost (pre d tail ys : List Byte) (l : T_Layout) (a : Int) (n : Word)
    (hs : 40 ≤ pre.length) (yl : ys.length = 16) (sz : n.toNat = d.length)
    (limit : d.length ≤ 67108864) (cap : pre.length < 2^64) (offset : sf_offset l a = pre.length) :
    sealSome (asSource (pre++d++tail)) (asSource (completed pre d tail ys l n)) (asSource ys) l a
      (pre.length+d.length : Nat) (pre.length+d.length : Nat) := by
  let r := completed pre d tail ys l n
  obtain ⟨valid,decl,szB,crcB⟩ := shared pre d tail ys l a n hs yl sz limit cap offset
  let q := finalHeader pre ys l n (crc d)
  have wrote := wrotePrefix pre q (d++tail) (by simp [q])
  have len : r.length = pre.length + d.length + tail.length := by simp [r,completed,FrameWordSource.output,Nat.add_assoc]
  have origin := checksumSpan pre d tail
  change sf_valid (asSource r) _ _ _ at valid
  have written : sf_wrote (asSource (pre++d++tail)) (asSource r) 0 pre.length := by simpa only [r,completed,q,finalHeader,List.append_assoc] using wrote
  change sealSome _ (asSource r) _ _ _ _ _
  unfold sealSome; dsimp only
  rw [lens,len,lens,yl,offset,origin]
  have diff : ((pre.length+d.length : Nat):Int)-pre.length = n.toNat := by omega
  rw [diff]
  repeat' first | assumption | exact And.intro (by omega) (by omega) | apply And.intro | rfl | omega

theorem copyPost (pre old d tail ys rest : List Byte) (l : T_Layout) (a : Int) (n : Word)
    (hs : 40 ≤ pre.length) (yl : ys.length = 16) (sz : n.toNat = d.length) (filled : old.length = d.length)
    (limit : d.length ≤ 67108864) (cap : pre.length < 2^64) (offset : sf_offset l a = pre.length) :
    copySome (asSource (pre++old++tail)) (asSource (completed pre d tail ys l n)) (asSource ys) (asSource (d++rest)) l a
      d.length (pre.length+d.length : Nat) := by
  let r := completed pre d tail ys l n
  obtain ⟨valid,decl,szB,crcB⟩ := shared pre d tail ys l a n hs yl sz limit cap offset
  let q := finalHeader pre ys l n (crc d)
  have ql : q.length = pre.length := by simp [q]
  have wrote := wrotePrefix (pre++old) (q++d) tail (by simp [ql,filled])
  simp only [List.length_append,filled] at wrote
  have origin : sf_checksum (asSource (d++rest)) 0 d.length = (crc d).toNat := by simpa using checksumSpan [] d rest
  have len : r.length = pre.length + d.length + tail.length := by simp [r,completed,FrameWordSource.output,Nat.add_assoc]
  have payload : ∀ i : Int, 0 ≤ i ∧ i < d.length →
      Makoto.Seq.get (asSource r) (pre.length+i) = Makoto.Seq.get (asSource (d++rest)) i := by
    intro i ⟨lo,hi⟩
    rw [← Int.toNat_of_nonneg lo,show (pre.length:Int)+i.toNat = ((pre.length+i.toNat:Nat):Int) by omega,atByte_source,atByte_source]
    have eqRes : r = q++(d++tail) := by simp only [r,q,completed,finalHeader,List.append_assoc]
    rw [eqRes]
    rw [← ql,appendRight,appendLeft _ _ _ (by omega),appendLeft _ _ _ (by omega)]
  change copySome _ (asSource r) _ _ _ _ _ _
  unfold copySome; dsimp only
  rw [lens,len,lens,yl,lens,List.length_append,offset,origin]
  rw [sz] at szB
  change sf_valid (asSource r) _ _ _ at valid
  change sf_wrote (asSource (pre++old++tail)) (asSource r) 0 (pre.length+d.length : Nat) at wrote
  repeat' first | assumption | exact And.intro (by omega) (by omega) | apply And.intro | rfl | omega
end Norito.Release.FrameSuccess
