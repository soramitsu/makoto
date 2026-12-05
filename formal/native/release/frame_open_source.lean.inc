import HeaderLink
import FrameSuccessLink
import audit.Norito.FramePadding
namespace Norito.Release.FrameOpen
open Norito.Release Norito.Release.HeaderContract Norito.Release.FrameSuccess Norito.Release.FramePrimitives
open MakotoPkg.m_frame MakotoPkg.m_payload
abbrev X (xs : List Byte) := asSource xs
SIGNED_POST

theorem validFields (xs ys : List Byte) (u a : Word) :
    sf_valid (X xs) u.toNat (X ys) a.toNat ↔
    let s := sf_offset (sf_declared (X xs)) a.toNat
    40 ≤ u.toNat ∧ u.toNat ≤ xs.length ∧ sf_metadata (X xs) (X ys) ∧ 40 ≤ s ∧ s ≤ u.toNat ∧
      sf_word (X xs) 23 8 = u.toNat-s ∧ sf_padded (X xs) s ∧ sf_word (X xs) 31 8 = sf_checksum (X xs) s u.toNat := by
  unfold sf_valid
  simp only [X,lens]
  grind

def padRead (xs : List Byte) (s : Nat) : Bool :=
  Norito.FramePadding.loop (fun i => (⟨atByte xs i⟩ : UInt8)) 40 (s-40)

theorem padIff (xs : List Byte) (s : Nat) (lo : 40 ≤ s) (hi : s ≤ xs.length) :
    padRead xs s = true ↔ sf_padded (X xs) s := by
  unfold padRead sf_padded
  rw [Norito.FramePadding.checked]
  constructor
  · intro bytes
    refine ⟨⟨by omega,by rw [lens];omega⟩,?_⟩
    intro i ⟨low,high⟩
    let k := i.toNat-40
    have read := bytes k (by dsimp [k];omega)
    have eq : i.toNat=40+k := by dsimp [k];omega
    rw [← Int.toNat_of_nonneg (by omega : 0≤i),atByte_source,eq]
    change ((atByte xs (40+k)).toNat : Int) = 0
    have eqByte : atByte xs (40+k)=0 := congrArg UInt8.toBitVec read
    rw [eqByte];rfl
  · intro spec i active
    have v := spec.2 ((40+i:Nat):Int) ⟨by omega,by omega⟩
    rw [atByte_source] at v
    have z : atByte xs (40+i) = 0 := BitVec.eq_of_toNat_eq (by change (atByte xs (40+i)).toNat = 0;omega)
    rw [z];rfl

def nativeOffset (l : T_Layout) (a : Word) := offsetValue ((reg l).setWidth 32) a
theorem offsetLink (l : T_Layout) (a : Word) :
    sf_offset l a.toNat = (nativeOffset l a).toNat := by
  have ok := (linkedPayloadStart l (reg l) a (regABI l)).2
  have v : (reg l).setWidth 32 < (3 : BitVec 32) := by cases l <;> decide
  have rwValue := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (offsetCorrect (reg l) a v)).2
  rw [rwValue] at ok;exact ok.symm

structure HeaderRegs where
  tag : Word
  layout : Word
  size : Word
  check : Word
  deriving DecidableEq

def extract (raw : Reply) : HeaderRegs :=
  ⟨raw.extractLsb' 192 64,raw.extractLsb' 128 64,raw.extractLsb' 64 64,raw.extractLsb' 0 64⟩

theorem extracts (tag layout size check : Word) : extract (pack tag layout size check) = ⟨tag,layout,size,check⟩ := by
  unfold extract pack
  congr 1 <;> ext i hi <;> simp only [BitVec.getElem_extractLsb']
  all_goals
    rw [BitVec.getLsbD_append (x:=(tag ++ layout) ++ size) (y:=check)]
    simp [BitVec.getLsbD_append (x:=tag ++ layout) (y:=size),BitVec.getLsbD_append (x:=tag) (y:=layout),
      BitVec.getLsbD_eq_getElem,hi,show ¬192+i<64 by omega,show ¬128+i<64 by omega,show ¬64+i<64 by omega,
      show 192+i-64=128+i by omega,show 128+i-64=64+i by omega,show 64+i-64=i by omega]

def bounded (xs ys : List Byte) : HeaderRegs := extract (HeaderContract.observed (atByte xs) (atByte ys)
  (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) 67108864).2

open Classical in
theorem headerAt (xs ys : List Byte) (cx : xs.length < 2^64) (cy : ys.length < 2^64) :
    let header := bounded xs ys
    (if sf_metadata (X xs) (X ys) then
       header.tag = 1 ∧ header.layout = reg (sf_declared (X xs)) ∧
       (header.size.toNat:Int) = sf_word (X xs) 23 8 ∧ (header.check.toNat:Int) = sf_word (X xs) 31 8
     else header = ⟨0,0,0,0⟩) := by
  classical
  unfold bounded
  rw [linkedBounded xs ys (67108864 : Word) cx cy]
  change (if sf_metadata (X xs) (X ys) then _ else _)
  unfold sourceResult
  by_cases ok : sf_metadata (X xs) (X ys)
  · have enough : 40 ≤ xs.length := by have h : (40:Int) ≤ Makoto.Seq.len (X xs) := ok.1.1.1.1.1.1;rw [lens] at h;omega
    have a := word_source xs 23 8 (by decide) (by omega)
    have b := word_source xs 31 8 (by decide) (by omega)
    simp only [if_pos ok,show sf_bounded_metadata (asSource xs) (asSource ys) (67108864:Word).toNat from ok,
      ↓reduceIte,encode,extracts]
    cases sf_declared (X xs) <;> simp_all [reg,HeaderWriter.tag,X]
  · simp only [if_neg ok,show ¬sf_bounded_metadata (asSource xs) (asSource ys) (67108864:Word).toNat from ok,
      ↓reduceIte,encode,extracts]

end Norito.Release.FrameOpen
