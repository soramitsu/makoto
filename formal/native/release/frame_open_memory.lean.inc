import FrameOpenLink
import FrameOpenChecksum
namespace Norito.Release.FrameOpen
open Norito.Release Norito.Release.HeaderContract Norito.Release.FrameSuccess Norito.Release.FramePrimitives Norito.Release.CrcCopy
open MakotoPkg.m_frame MakotoPkg.m_payload
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def reaches (input schema u a ret : Word) (xs ys : List Byte) : Bool :=
  let h := bounded xs ys
  called input schema (wordLen xs) (wordLen ys) u a h.tag h.layout h.size h.check (paddingFlag xs (sourceStart xs a)) ret

theorem reachesIff (input schema u a ret : Word) (xs ys : List Byte) (cx : xs.length<2^64) (cy : ys.length<2^64)
    (ib : input ≤ (18446744073709551615:Word)-wordLen xs) (sb : schema ≤ (18446744073709551615:Word)-wordLen ys)
    (nn : wordLen xs=0 ∨ input≠0) :
    reaches input schema u a ret xs ys = true ↔ beforeCrc xs ys u a ∧ sourceStart xs a < u := by
  classical
  let h := bounded xs ys;let s := sourceStart xs a
  have cap : (wordLen xs).toNat = xs.length := Nat.mod_eq_of_lt cx
  have fields := headerAt xs ys cx cy
  unfold reaches
  rw [calls _ _ _ _ _ _ _ _ _ _ _ _ (nativeABI input schema a xs ys cx cy ib sb nn)]
  by_cases md : sf_metadata (X xs) (X ys)
  · rw [if_pos md] at fields
    obtain ⟨tag,layout,size,_⟩ := fields
    change (h.size.toNat:Int) = sf_word (X xs) 23 8 at size
    unfold needs;rw [tag,layout,decide_eq_true_eq]
    change (40 ≤ u ∧ u ≤ wordLen xs ∧ (1:Word)=1 ∧ 40≤s ∧ s<u ∧ u-s=h.size ∧
      (s=40 ∨ paddingFlag xs s=1)) ↔ beforeCrc xs ys u a ∧ s<u
    constructor
    · rintro ⟨lo,hi,_,start,strict,sz,pad⟩
      change u.toNat ≤ (wordLen xs).toNat at hi;rw [cap] at hi
      have lt : s.toNat<u.toNat := strict
      have low : 40 ≤ s.toNat := start
      have equal : sf_word (X xs) 23 8 = (u.toNat:Int)-s.toNat := by
        rw [←size,←sz,BitVec.toNat_sub_of_le (BitVec.le_of_lt strict)];omega
      exact ⟨⟨lo,hi,md,low,Nat.le_of_lt lt,equal,(paddingCompare xs s low (by omega)).mp pad⟩,strict⟩
    · rintro ⟨⟨lo,hi,_,low,sw,sz,pad⟩,strict⟩
      change sf_word (X xs) 23 8 = (u.toNat:Int)-s.toNat at sz
      change s.toNat ≤ u.toNat at sw
      refine ⟨lo,by change u.toNat ≤ (wordLen xs).toNat;omega,rfl,low,strict,?_,
        (paddingCompare xs s low (by omega)).mpr pad⟩
      apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_sub_of_le (BitVec.le_of_lt strict)];omega
  · rw [if_neg md] at fields
    rw [fields];simp [needs,beforeCrc,md]

/-- All physical bytes in a returned read-only CRC execution are preserved
    outside its private call frame. -/
theorem readRetains {orig base beginAt upto stack count ret final}
    (trace : RangeRun orig base beginAt upto stack count ret final) :
    ∀ p, outside p stack count → final p=orig p := by
  cases trace with
  | empty => intros;rfl
  | helper pos separate call => exact (CrcCopyResult.returned call separate (by simp)).2

/-- The three little-endian words occupy consecutive slots on the indirect result ABI. -/
def resultByte (r : BitVec 192) (i : Nat) : Byte :=
  (r >>> ((2-i/8)*64 + (i%8)*8)).setWidth 8

def writeResult (out : Word) (r : BitVec 192) (m : Heap) : Heap := fun p =>
  if (out.toNat:Int) ≤ p ∧ p < (out.toNat:Int)+24 then resultByte r (p-out.toNat).toNat else m p

/-- Direct scalar stores target only the 24-byte return loan. The caller
    sees the CRC heap exactly on paths whose linked BL actually executes. -/
def afterCalls (hit : Bool) (initial final : Heap) : Heap := if hit then final else initial

theorem physicalViews (out input schema u a ret : Word) (xs ys : List Byte) (orig final : Heap)
    (outsideMem unseen : FrameSuccess.Mem) (visible : Word → Bool) (stack stackSize : Int)
    (cx : xs.length<2^64) (cy : ys.length<2^64)
    (ib : input ≤ (18446744073709551615:Word)-wordLen xs) (sb : schema ≤ (18446744073709551615:Word)-wordLen ys)
    (nn : wordLen xs=0 ∨ input≠0) (nonwrap : input.toNat + xs.length ≤ 2^64)
    (mapping : observe input visible unseen orig = view xs outsideMem)
    (loan : ∀ j : Word, j.toNat < xs.length → visible j = true)
    (stackLoan : ∀ j : Word, visible j=true → outside ((input+j).toNat:Int) stack stackSize)
    (executed : reaches input schema u a ret xs ys = true →
      RangeRun orig input (sourceStart xs a).toNat u.toNat stack stackSize ret final) :
    let hit := reaches input schema u a ret xs ys
    let native := machine out input schema u a ret xs ys
    let memory := writeResult out native.2 (afterCalls hit orig final)
    native = (true,encodeFrame (expected xs ys u a)) ∧ openPost (X xs) (X ys) u.toNat a.toNat (expected xs ys u a) ∧
    (∀ i : Nat, i<24 → memory ((out.toNat:Int)+i) = resultByte (encodeFrame (expected xs ys u a)) i) ∧
    (∀ p, outside p out.toNat 24 → outside p stack stackSize → memory p = orig p) := by
  have dispatched := reachesIff input schema u a ret xs ys cx cy ib sb nn
  have agrees : agreesCrc xs ys u a ret := by
    intro before
    let s := sourceStart xs a
    have within := before.2.2.2.2.1
    have bound := before.2.1
    change s.toNat ≤ u.toNat at within
    by_cases empty : s = u
    · have zero := (rangeCheck xs s.toNat u.toNat 0 input orig orig outsideMem unseen visible stack stackSize
        ⟨within,bound⟩ (by omega) mapping (fun j _ hi => loan j (by omega)) stackLoan (.empty (by rw [empty]))).1
      simpa only [s,empty,if_pos rfl] using zero
    · have lt : s < u := by
        change s.toNat < u.toNat
        exact Nat.lt_of_le_of_ne within (fun eq => empty (BitVec.eq_of_toNat_eq eq))
      have hit := dispatched.mpr ⟨before,lt⟩
      have read := (rangeCheck xs s.toNat u.toNat ret input orig final outsideMem unseen visible stack stackSize
        ⟨within,bound⟩ (by omega) mapping (fun j _ hi => loan j (by omega)) stackLoan (executed hit)).1
      have neq : s.toNat ≠ u.toNat := fun eq => empty (BitVec.eq_of_toNat_eq eq)
      simpa only [if_neg (Ne.symm empty),if_neg neq,s] using read
  have raw := sourceReturn out input schema u a ret xs ys cx cy ib sb nn agrees
  dsimp only
  rw [raw]
  refine ⟨rfl,sourcePost _ _ _ _,?_,?_⟩
  · intro i hi
    rw [writeResult,if_pos ⟨by omega,by omega⟩,show ((out.toNat:Int)+i-out.toNat).toNat=i by omega]
  · intro p miss privateFrame
    unfold outside at miss
    rw [writeResult,if_neg (by omega)]
    unfold afterCalls
    split
    · rename_i hit; exact readRetains (executed hit) p privateFrame
    · rfl

private theorem inputView (base : Word) (n : Nat) (orig : Heap) (visible : Word → Bool) (unseen : FrameSuccess.Mem)
    (bound : base.toNat+n ≤ 2^64) (loan : ∀ j : Word, j.toNat<n → visible j=true) :
    observe base visible unseen orig = view (readInput base.toNat n orig) (observe base visible unseen orig) := by
  funext j
  by_cases read : j.toNat<n
  · have addr : (base+j).toNat=base.toNat+j.toNat := BitVec.toNat_add_of_lt (by omega)
    simp only [view,readInput,List.length_ofFn,if_pos read,observe,loan j read,if_true,addr,Int.natCast_add]
    simp [atByte,List.getD_eq_getElem?_getD,read]
  · simp [view,readInput,read]

/-- Both immutable slice arguments are the physical byte ranges in the same
    pre-call heap. The only public writes are the bytes of the returned Option. -/
theorem physical (out input schema capacity schemaLen u a ret : Word) (orig final : Heap)
    (stack stackSize : Int) (visible : Word → Bool) (unseen : FrameSuccess.Mem)
    (ib : input ≤ (18446744073709551615:Word)-capacity) (sb : schema ≤ (18446744073709551615:Word)-schemaLen)
    (nn : capacity=0 ∨ input≠0) (nonwrap : input.toNat+capacity.toNat ≤ 2^64)
    (resultBound : out.toNat+24 ≤ 2^64)
    (resultInput : out.toNat+24 ≤ input.toNat ∨ input.toNat+capacity.toNat ≤ out.toNat)
    (resultSchema : out.toNat+24 ≤ schema.toNat ∨ schema.toNat+schemaLen.toNat ≤ out.toNat)
    (schemaStack : ∀ i < schemaLen.toNat, outside ((schema.toNat:Int)+i) stack stackSize)
    (loan : ∀ j : Word, j.toNat<capacity.toNat → visible j=true)
    (stackLoan : ∀ j : Word, visible j=true → outside ((input+j).toNat:Int) stack stackSize)
    (executed : let xs:=readInput input.toNat capacity.toNat orig
      let ys:=readInput schema.toNat schemaLen.toNat orig
      reaches input schema u a ret xs ys = true →
        RangeRun orig input (sourceStart xs a).toNat u.toNat stack stackSize ret final) :
    let xs:=readInput input.toNat capacity.toNat orig
    let ys:=readInput schema.toNat schemaLen.toNat orig
    let native:=machine out input schema u a ret xs ys
    let memory:=writeResult out native.2 (afterCalls (reaches input schema u a ret xs ys) orig final)
    native = (true,encodeFrame (expected xs ys u a)) ∧ openPost (X xs) (X ys) u.toNat a.toNat (expected xs ys u a) ∧
    (∀ i : Nat, i<24 → memory ((out+BitVec.ofNat 64 i).toNat:Int) = resultByte (encodeFrame (expected xs ys u a)) i) ∧
    (∀ p, outside p out.toNat 24 → outside p stack stackSize → memory p = orig p) ∧
    (∀ i < capacity.toNat, memory ((input.toNat:Int)+i) = orig ((input.toNat:Int)+i)) ∧
    (∀ i < schemaLen.toNat, memory ((schema.toNat:Int)+i) = orig ((schema.toNat:Int)+i)) := by
  let xs:=readInput input.toNat capacity.toNat orig
  let ys:=readInput schema.toNat schemaLen.toNat orig
  have xl : xs.length=capacity.toNat := by simp [xs,readInput]
  have yl : ys.length=schemaLen.toNat := by simp [ys,readInput]
  have xw : wordLen xs=capacity := by simp [wordLen,xl]
  have yw : wordLen ys=schemaLen := by simp [wordLen,yl]
  have checked := physicalViews out input schema u a ret xs ys orig final (observe input visible unseen orig) unseen visible stack stackSize
    (xl ▸ capacity.isLt) (yl ▸ schemaLen.isLt) (xw ▸ ib) (yw ▸ sb) (xw ▸ nn) (xl ▸ nonwrap)
    (inputView input capacity.toNat orig visible unseen nonwrap loan) (xl ▸ loan) stackLoan executed
  obtain ⟨value,post,writes,preserves⟩ := checked
  refine ⟨value,post,?_,preserves,?_,?_⟩
  · intro i hi
    have ix : (BitVec.ofNat 64 i).toNat=i := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by omega),ix,Int.natCast_add]
    exact writes i hi
  · intro i hi
    have ix : (BitVec.ofNat 64 i).toNat=i := Nat.mod_eq_of_lt (by have := capacity.isLt;omega)
    have within : (BitVec.ofNat 64 i).toNat < capacity.toNat := by rw [ix];exact hi
    have separate := stackLoan (BitVec.ofNat 64 i) (loan _ within)
    rw [BitVec.toNat_add_of_lt (by omega),ix,Int.natCast_add] at separate
    exact preserves _ (by unfold outside;omega) separate
  · intro i hi
    exact preserves _ (by unfold outside;omega) (schemaStack i hi)

#print axioms physical
end Norito.Release.FrameOpen
open Lean in
run_cmd do
  let mut allowed := #[`propext,`Classical.choice,`Quot.sound]
  for dep in #[`Norito.Release.FrameOpen.linked,`Norito.Release.FrameOpen.calls,
      `Norito.Release.HeaderContract.observedAgrees,`Norito.Release.FramePrimitives.offsetCorrect] do
    for ax in ← collectAxioms dep do allowed := allowed.push ax
  for ax in ← collectAxioms `Norito.Release.FrameOpen.physical do
    unless allowed.contains ax do throwError "unexpected frame reader dependency {ax}"
