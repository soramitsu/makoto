import HeaderWire
import MakotoPkg.Defs
import Makoto.Proof.Word
import Makoto.Proof.Seq
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace Norito.Release.HeaderContract
open MakotoPkg.m_frame MakotoPkg.m_payload

def asSource (xs : List Byte) : List Int := xs.map (fun b => (b.toNat : Int))
def atByte (xs : List Byte) (i : Nat) : Byte := xs.getD i 0

theorem atByte_source (xs : List Byte) (i : Nat) :
    Makoto.Seq.get (asSource xs) (i : Int) = ((atByte xs i).toNat : Int) := by
  by_cases h : i < xs.length <;> simp [Makoto.Seq.get, asSource, atByte, List.getD_eq_getElem?_getD, h]

private theorem byteRange (xs : List Byte) :
    ∀ j : Int, 0 ≤ j → j < Makoto.Seq.len (asSource xs) →
    0 ≤ Makoto.Seq.get (asSource xs) j ∧ Makoto.Seq.get (asSource xs) j ≤ 255 := by
  intro j lo _
  rw [← Int.toNat_of_nonneg lo, atByte_source]
  have b := (atByte xs j.toNat).isLt
  change (atByte xs j.toNat).toNat < 256 at b
  omega

theorem word_source (xs : List Byte) (off n : Nat) (width : n ≤ 8) (fit : off+n ≤ xs.length) :
    sf_word (asSource xs) off n = ((word (atByte xs) off n).toNat : Int) := by
  have len : Makoto.Seq.len (asSource xs) = (xs.length : Int) := by simp [Makoto.Seq.len,asSource]
  induction n with
  | zero =>
    rw [sf_word.eq_def, dif_pos ⟨byteRange _,by omega⟩]; rfl
  | succ n ih =>
    rw [sf_word.eq_def, dif_pos ⟨byteRange _,by omega⟩, dif_neg (by omega)]
    dsimp only
    rw [show ((n+1 : Nat) : Int)-1 = (n : Int) by omega, ih (by omega) (by omega),
      show (off : Int)+n = ((off+n : Nat) : Int) by omega, atByte_source]
    let b := atByte xs (off+n)
    have wide : Makoto.ofBits false (b.setWidth 64) = (b.toNat : Int) := by
      have small := b.isLt; change b.toNat < 256 at small
      simp [Makoto.ofBits, Nat.mod_eq_of_lt (show b.toNat < 2^64 by omega)]
    have shift := Makoto.Word.shl_wrap (b.setWidth 64) ((n : Int)*8)
    rw [wide] at shift
    change Makoto.bor 64 false _ ((b.toNat * Makoto.pow2 ((n : Int)*8)) % _) = _
    rw [show (2:Int)^64 = 18446744073709551616 by decide] at shift
    rw [← shift]
    unfold Makoto.bor
    rw [Makoto.Word.ofInt_ofBits]
    change Makoto.ofBits false ((BitVec.ofInt 64 (Makoto.ofBits false (word (atByte xs) off n))) ||| _) = _
    rw [Makoto.Word.ofInt_ofBits]
    rfl

private theorem schema_source (xs ys : List Byte) :
    (∀ i : Int, 0 ≤ i ∧ i < 16 → Makoto.Seq.get (asSource xs) (6+i) = Makoto.Seq.get (asSource ys) i) ↔
    ∀ i ∈ List.range 16, atByte xs (6+i) = atByte ys i := by
  constructor
  · intro all i hi
    have hn := List.mem_range.mp hi
    have eq := all i (by omega)
    rw [show (6 : Int) + i = ((6+i : Nat) : Int) by omega, atByte_source, atByte_source] at eq
    exact BitVec.eq_of_toNat_eq (by omega)
  · intro all i bound
    obtain ⟨lo,hi⟩ := bound
    have eq := all i.toNat (by simp; omega)
    rw [← Int.toNat_of_nonneg lo, show (6 : Int)+i.toNat = ((6+i.toNat : Nat) : Int) by omega,
      atByte_source,atByte_source,eq]

private theorem codeByte (b : Byte) (n : Nat) (small : n < 256) :
    ((b.toNat : Int) = (n : Int)) ↔ b = BitVec.ofNat 8 n := by
  simp only [Int.ofNat_inj]; constructor
  · intro h; rw [← h]; simp
  · rintro rfl; simp [Nat.mod_eq_of_lt small]

private theorem lengths (xs : List Byte) (small : xs.length < 2^64) :
    (BitVec.ofNat 64 xs.length).toNat = xs.length := by simp [Nat.mod_eq_of_lt small]

theorem bounded_source (xs ys : List Byte) (m : Word) (hx : xs.length < 2^64) (hy : ys.length < 2^64) :
    sf_bounded_metadata (asSource xs) (asSource ys) m.toNat ↔
      valid (atByte xs) (atByte ys) (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) m = true := by
  have lens (ls : List Byte) : Makoto.Seq.len (asSource ls) = (ls.length : Int) := by simp [asSource,Makoto.Seq.len]
  have xl : (40 : Word) ≤ BitVec.ofNat 64 xs.length ↔ 40 ≤ (xs.length : Int) := by
    change (40 : Nat) ≤ (BitVec.ofNat 64 xs.length).toNat ↔ _
    rw [lengths _ hx]; omega
  have yl : BitVec.ofNat 64 ys.length = 16 ↔ (ys.length : Int) = 16 := by
    constructor
    · intro h; have v := congrArg BitVec.toNat h; rw [lengths _ hy] at v; change ys.length = 16 at v; omega
    · intro h; rw [show ys.length = 16 by omega]; rfl
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,xl,yl]
  unfold sf_bounded_metadata sf_magic
  rw [schema_source]; simp only [lens]
  by_cases full : 40 ≤ (xs.length : Int)
  · have toWord : sf_word (asSource xs) 23 8 = _ := word_source xs 23 8 (by decide) (by omega)
    rw [toWord]
    have byteEq (i k : Nat) (hk : k < 256) :
        Makoto.Seq.get (asSource xs) i = (k : Int) ↔ atByte xs i = BitVec.ofNat 8 k := by
      rw [atByte_source]; exact codeByte _ _ hk
    have h0v78 : Makoto.Seq.get (asSource xs) 0 = 78 ↔ atByte xs 0 = 78 := byteEq 0 78 (by decide)
    have h1v82 : Makoto.Seq.get (asSource xs) 1 = 82 ↔ atByte xs 1 = 82 := byteEq 1 82 (by decide)
    have h2v84 : Makoto.Seq.get (asSource xs) 2 = 84 ↔ atByte xs 2 = 84 := byteEq 2 84 (by decide)
    have h3v48 : Makoto.Seq.get (asSource xs) 3 = 48 ↔ atByte xs 3 = 48 := byteEq 3 48 (by decide)
    have h4v0 : Makoto.Seq.get (asSource xs) 4 = 0 ↔ atByte xs 4 = 0 := byteEq 4 0 (by decide)
    have h22v0 : Makoto.Seq.get (asSource xs) 22 = 0 ↔ atByte xs 22 = 0 := byteEq 22 0 (by decide)
    have h5v0 : Makoto.Seq.get (asSource xs) 5 = 0 ↔ atByte xs 5 = 0 := byteEq 5 0 (by decide)
    have h39v0 : Makoto.Seq.get (asSource xs) 39 = 0 ↔ atByte xs 39 = 0 := byteEq 39 0 (by decide)
    have h39v2 : Makoto.Seq.get (asSource xs) 39 = 2 ↔ atByte xs 39 = 2 := byteEq 39 2 (by decide)
    have h5v1 : Makoto.Seq.get (asSource xs) 5 = 1 ↔ atByte xs 5 = 1 := byteEq 5 1 (by decide)
    rw [h0v78, h1v82, h2v84, h3v48, h4v0, h22v0, h5v0, h39v0, h39v2, h5v1]
    simp only [full,true_and,and_true,BitVec.le_def,Int.ofNat_le]
    grind
  · simp [full]

noncomputable def sourceResult (xs ys : List Byte) (maximum : Int) : Option T_Header :=
  open Classical in
  if sf_bounded_metadata (asSource xs) (asSource ys) maximum then
    some ⟨sf_declared (asSource xs), sf_word (asSource xs) 23 8, sf_word (asSource xs) 31 8⟩
  else none

def encode : Option T_Header → Reply
  | none => pack 0 0 0 0
  | some h => pack 1 (match h.f_layout with | .v_Fixed => 0 | .v_Compact => 1 | .v_Dense => 2)
                  (BitVec.ofInt 64 h.f_size) (BitVec.ofInt 64 h.f_checksum)

/-- The source postcondition determines one Option value, including the rejection branch. -/
def specified (x y : List Int) (m : Int) : Option T_Header → Prop
  | none => ¬sf_bounded_metadata x y m
  | some h => sf_bounded_metadata x y m ∧ h.f_size ≤ m ∧ h.f_layout = sf_declared x ∧
              h.f_size = sf_word x 23 8 ∧ h.f_checksum = sf_word x 31 8

theorem uniqueSource (xs ys : List Byte) (m : Int) (r : Option T_Header)
    (h : specified (asSource xs) (asSource ys) m r) : r = sourceResult xs ys m := by
  cases r with
  | none => simp [sourceResult, show ¬sf_bounded_metadata (asSource xs) (asSource ys) m from h]
  | some v =>
    rcases v with ⟨layout,size,crc⟩
    obtain ⟨ok,_,hl,hs,hc⟩ := h
    simp only at hl hs hc
    simp [sourceResult,ok,hl,hs,hc]

theorem wire_source (xs ys : List Byte) (m : Word) (hx : xs.length < 2^64) (hy : ys.length < 2^64) :
    wireReply (atByte xs) (atByte ys) (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) m =
      encode (sourceResult xs ys m.toNat) := by
  classical
  unfold wireReply sourceResult
  have equivalence := bounded_source xs ys m hx hy
  by_cases ok : sf_bounded_metadata (asSource xs) (asSource ys) m.toNat
  · rw [if_pos (equivalence.mp ok),if_pos ok]
    have enough : 40 ≤ xs.length := by
      have h := ok.1.1.1.1.1.1
      change (40 : Int) ≤ Makoto.Seq.len (asSource xs) at h
      simp [Makoto.Seq.len,asSource] at h; omega
    have sz : sf_word (asSource xs) 23 8 = _ := word_source xs 23 8 (by decide) (by omega)
    have crc : sf_word (asSource xs) 31 8 = _ := word_source xs 31 8 (by decide) (by omega)
    have minor : Makoto.Seq.get (asSource xs) 5 = 1 ↔ atByte xs 5 = 1 :=
      (atByte_source xs 5) ▸ codeByte (atByte xs 5) 1 (by decide)
    have flags : Makoto.Seq.get (asSource xs) 39 = 2 ↔ atByte xs 39 = 2 :=
      (atByte_source xs 39) ▸ codeByte (atByte xs 39) 2 (by decide)
    simp only [if_pos ok,encode,sf_declared,minor,flags,sz,crc,tagLayout]
    split <;> repeat' split <;> simp_all
  · rw [if_neg (fun h => ok (equivalence.mpr h)),if_neg ok]; rfl

/-- Read the Option tag, closed Layout discriminant and unsigned fields from the indirect result slot. -/
def decode (r : Reply) : Option T_Header :=
  if r.extractLsb' 192 64 != (1 : Word) then none else
  let l := r.extractLsb' 128 64
  some ⟨if l = 2 then .v_Dense else if l = 1 then .v_Compact else .v_Fixed,
        (r.extractLsb' 64 64).toNat,(r.extractLsb' 0 64).toNat⟩

private theorem unpack (a b c d : Word) :
    (pack a b c d).extractLsb' 192 64 = a ∧ (pack a b c d).extractLsb' 128 64 = b ∧
    (pack a b c d).extractLsb' 64 64 = c ∧ (pack a b c d).extractLsb' 0 64 = d := by
  unfold pack
  refine ⟨?_,?_,?_,?_⟩ <;> ext i hi <;> simp only [BitVec.getElem_extractLsb']
  all_goals
    rw [BitVec.getLsbD_append (x:=(a ++ b) ++ c) (y:=d)]
    simp [BitVec.getLsbD_append (x:=a ++ b) (y:=c),BitVec.getLsbD_append (x:=a) (y:=b),
      BitVec.getLsbD_eq_getElem,hi, show ¬ 192+i < 64 by omega, show ¬ 128+i < 64 by omega, show ¬ 64+i < 64 by omega,
       show 192+i-64 = 128+i by omega,show 128+i-64 = 64+i by omega,show 64+i-64 = i by omega]

theorem decodeSource (xs ys : List Byte) (m : Word) :
    decode (encode (sourceResult xs ys m.toNat)) = sourceResult xs ys m.toNat := by
  classical
  unfold sourceResult
  split
  · rename_i ok
    have enough : 40 ≤ xs.length := by
      have h : (40 : Int) ≤ Makoto.Seq.len (asSource xs) := ok.1.1.1.1.1.1
      simp [Makoto.Seq.len,asSource] at h; omega
    have sz : sf_word (asSource xs) 23 8 = _ := word_source xs 23 8 (by decide) (by omega)
    have crc : sf_word (asSource xs) 31 8 = _ := word_source xs 31 8 (by decide) (by omega)
    cases sf_declared (asSource xs) <;>
      simp [encode,decode,sz,crc,(unpack ..).1,(unpack ..).2.1,(unpack ..).2.2.1,(unpack ..).2.2.2]
  · simp [encode,decode,(unpack ..).1]

end Norito.Release.HeaderContract
