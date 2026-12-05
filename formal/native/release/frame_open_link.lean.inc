import FrameOpenSource
import FrameOpenCalls
namespace Norito.Release.FrameOpen
open Norito.Release Norito.Release.HeaderContract Norito.Release.FrameSuccess Norito.Release.FramePrimitives
open MakotoPkg.m_frame MakotoPkg.m_payload
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
def sourceStart (xs : List Byte) (align : Word) := nativeOffset (sf_declared (X xs)) align
def paddingFlag (xs : List Byte) (s : Word) : Word := if padRead xs s.toNat then 1 else 0
def wordLen (xs : List Byte) : Word := BitVec.ofNat 64 xs.length

/-- The native program reaches the final checksum comparison only after all preceding checks. -/
def beforeCrc (xs ys : List Byte) (u a : Word) :=
  let s := sourceStart xs a
  40 ≤ u.toNat ∧ u.toNat ≤ xs.length ∧ sf_metadata (X xs) (X ys) ∧
    40 ≤ s.toNat ∧ s.toNat ≤ u.toNat ∧ sf_word (X xs) 23 8 = (u.toNat:Int)-s.toNat ∧ sf_padded (X xs) s.toNat

def machine (out input schema u a ret : Word) (xs ys : List Byte) :=
  let h := bounded xs ys
  observed out input schema (wordLen xs) (wordLen ys) u a h.tag h.layout h.size h.check (paddingFlag xs (sourceStart xs a)) ret

def agreesCrc (xs ys : List Byte) (u a ret : Word) : Prop :=
  beforeCrc xs ys u a →
    let s := sourceStart xs a
    (((if u=s then 0 else ret : Word).toNat):Int) = sf_checksum (X xs) s.toNat u.toNat

private theorem flag (xs : List Byte) (s : Word) : paddingFlag xs s ≤ 1 := by
  unfold paddingFlag;split <;> decide

theorem paddingCompare (xs : List Byte) (s : Word) (low : 40 ≤ s.toNat) (high : s.toNat ≤ xs.length) :
    (s=40 ∨ paddingFlag xs s = 1) ↔ sf_padded (X xs) s.toNat := by
  rw [← padIff _ _ low high]
  constructor
  · rintro (rfl|set)
    · rfl
    · unfold paddingFlag at set;split at set <;> simp_all
  · intro ok;right;simp [paddingFlag,ok]

private theorem metadataFacts (xs ys : List Byte) (ok : sf_metadata (X xs) (X ys)) :
    ys.length = 16 ∧ sf_word (X xs) 23 8 ≤ 67108864 := by
  have len : Makoto.Seq.len (X ys) = 16 := ok.1.1.1.1.1.2
  rw [lens] at len;exact ⟨by omega,ok.2⟩

theorem accepted (xs ys : List Byte) (u a ret : Word) (cx : xs.length<2^64) (cy : ys.length<2^64) (crc : agreesCrc xs ys u a ret) :
    let h := bounded xs ys
    accept (wordLen xs) u a h.tag h.layout h.size h.check (paddingFlag xs (sourceStart xs a)) ret = true ↔
      sf_valid (X xs) u.toNat (X ys) a.toNat := by
  classical
  dsimp only
  let h := bounded xs ys
  let s := sourceStart xs a
  have cap : (wordLen xs).toNat = xs.length := Nat.mod_eq_of_lt cx
  have off : sf_offset (sf_declared (X xs)) a.toNat = (s.toNat:Int) := offsetLink _ _
  have facts := headerAt xs ys cx cy
  by_cases metadata : sf_metadata (X xs) (X ys)
  · rw [if_pos metadata] at facts
    obtain ⟨tag,layout,size,check⟩ := facts
    change (h.size.toNat:Int) = sf_word (X xs) 23 8 at size
    change (h.check.toNat:Int) = sf_word (X xs) 31 8 at check
    rw [validFields,off]
    unfold accept
    rw [tag,layout,decide_eq_true_eq]
    change (40 ≤ u ∧ u ≤ wordLen xs ∧ (1:Word)=1 ∧ 40 ≤ s ∧ s ≤ u ∧ u-s = h.size ∧
      (s=40 ∨ paddingFlag xs s=1) ∧ h.check = (if u=s then 0 else ret)) ↔ _
    constructor
    · rintro ⟨lo,hi,_,start,within,sized,pad,same⟩
      change 40 ≤ u.toNat at lo;change u.toNat ≤ (wordLen xs).toNat at hi;rw [cap] at hi
      change 40 ≤ s.toNat at start
      have sw : s.toNat ≤ u.toNat := within
      have sz : sf_word (X xs) 23 8 = (u.toNat:Int)-s.toNat := by
        rw [← size,← sized,BitVec.toNat_sub_of_le within];omega
      have pd := (paddingCompare xs s start (by omega)).mp pad
      have cr := crc ⟨lo,hi,metadata,start,sw,sz,pd⟩
      refine ⟨lo,hi,metadata,by omega,by omega,sz,pd,?_⟩
      change (((if u=s then 0 else ret : Word).toNat):Int) = _ at cr
      exact check.symm.trans ((congrArg (fun x : Word => (x.toNat:Int)) same).trans cr)
    · rintro ⟨lo,hi,_,start,within,sized,pad,correct⟩
      have fits : s ≤ u := by change s.toNat ≤ u.toNat;omega
      have sz : u-s = h.size := by apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_sub_of_le fits];omega
      have low : 40 ≤ s.toNat := by omega
      have cr := crc ⟨lo,hi,metadata,low,fits,sized,pad⟩
      refine ⟨by exact lo,by change u.toNat ≤ (wordLen xs).toNat;omega,rfl,by change 40 ≤ s.toNat;omega,fits,sz,
        (paddingCompare xs s (by omega) (by omega)).mpr pad,?_⟩
      change (((if u=s then 0 else ret : Word).toNat):Int) = _ at cr
      apply BitVec.eq_of_toNat_eq;exact_mod_cast check.trans (correct.trans cr.symm)
  · rw [if_neg metadata] at facts
    rw [facts,validFields]
    simp [accept,metadata]

def encodeFrame : Option T_Frame → BitVec 192
  | none => 0
  | some f => reply (BitVec.ofInt 64 f.f_start) (reg f.f_layout)

open Classical in
noncomputable def expected (xs ys : List Byte) (u a : Word) : Option T_Frame :=
  if sf_valid (X xs) u.toNat (X ys) a.toNat then some ⟨(sourceStart xs a).toNat,sf_declared (X xs)⟩ else none

theorem sourcePost (xs ys : List Byte) (u a : Word) :
    openPost (X xs) (X ys) u.toNat a.toNat (expected xs ys u a) := by
  classical
  unfold expected
  split
  · rename_i valid
    obtain ⟨lo,hi,metadata,slo,shi,sz,pad,crc⟩ := (validFields xs ys u a).mp valid
    obtain ⟨sch,limit⟩ := metadataFacts xs ys metadata
    have offset := offsetLink (sf_declared (X xs)) a
    change sf_offset _ _ = ((sourceStart xs a).toNat:Int) at offset
    simp only [openPost,lens];grind
  · assumption

theorem nativeABI (input schema a : Word) (xs ys : List Byte) (cx : xs.length<2^64) (cy : ys.length<2^64)
    (ib : input ≤ (18446744073709551615:Word)-wordLen xs) (sb : schema ≤ (18446744073709551615:Word)-wordLen ys)
    (nn : wordLen xs=0 ∨ input≠0) :
    validABI input schema (wordLen xs) (wordLen ys) (bounded xs ys).tag (bounded xs ys).layout
      (paddingFlag xs (sourceStart xs a)) = true := by
  have fields := headerAt xs ys cx cy
  unfold validABI;apply decide_eq_true
  refine ⟨ib,sb,?_,?_,flag _ _,nn⟩
  all_goals by_cases metadata : sf_metadata (X xs) (X ys)
  · rw [if_pos metadata] at fields;change (bounded xs ys).tag ≤ 1;rw [fields.1];decide
  · rw [if_neg metadata] at fields;change (bounded xs ys).tag ≤ 1;rw [fields];decide
  · rw [if_pos metadata] at fields;change (bounded xs ys).layout ≤ 2;rw [fields.2.1];cases sf_declared (X xs) <;> decide
  · rw [if_neg metadata] at fields;change (bounded xs ys).layout ≤ 2;rw [fields];decide

theorem sourceReturn (out input schema u a ret : Word) (xs ys : List Byte)
    (cx : xs.length<2^64) (cy : ys.length<2^64)
    (ib : input ≤ (18446744073709551615:Word)-wordLen xs) (sb : schema ≤ (18446744073709551615:Word)-wordLen ys)
    (nn : wordLen xs=0 ∨ input≠0) (crc : agreesCrc xs ys u a ret) :
    machine out input schema u a ret xs ys = (true,encodeFrame (expected xs ys u a)) := by
  classical
  let h := bounded xs ys
  have fields := headerAt xs ys cx cy
  have dom := nativeABI input schema a xs ys cx cy ib sb nn
  have hw := linked out input schema (wordLen xs) (wordLen ys) u a h.tag h.layout h.size h.check (paddingFlag xs (sourceStart xs a)) ret dom
  obtain ⟨cover,raw⟩ := Bool.and_eq_true_iff.mp hw
  have sat := accepted xs ys u a ret cx cy crc
  apply Prod.ext
  · exact cover
  · unfold machine
    rw [beq_iff_eq.mp (of_decide_eq_true raw)]
    by_cases valid : sf_valid (X xs) u.toNat (X ys) a.toNat
    · have metadata := ((validFields xs ys u a).mp valid).2.2.1
      rw [if_pos metadata] at fields
      rw [if_pos (sat.mpr valid)]
      simp [expected,valid,encodeFrame,h,fields.2.1,sourceStart,nativeOffset]
    · simp only [if_neg (mt sat.mp valid),expected,if_neg valid,encodeFrame,h]

end Norito.Release.FrameOpen
