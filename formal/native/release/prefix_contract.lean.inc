import PrefixSource
set_option linter.unusedSimpArgs false
namespace Norito.Release.PrefixResult
open Norito.Release.Utf8Pack MakotoPkg.m_payload

def getPrefix (xs : List B) (p e : Nat) (compact : Bool) : Answer :=
  if p≤e ∧ e≤xs.length then
    if compact then machine (rd xs) 0 p 0 (e-p) else
    if p+8≤e then some ((pack xs p 8).toNat,p+8) else none
  else none

private theorem positiveWidth {r p v n} (code : Code r p v n) : 0<n := by cases code <;> omega

theorem prefixGraph (xs : List B) (p e v q : Nat) (compact : Bool) :
    getPrefix xs p e compact = some (v,q) ↔ q≤e ∧ e≤xs.length ∧ v<2^64 ∧
      sf_prefix (source xs) p q compact v := by
  unfold getPrefix
  by_cases fit : p≤e ∧ e≤xs.length
  · rw [if_pos fit]
    cases compact with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      rw [show sf_prefix (source xs) p q false v ↔
          p<q ∧ q≤xs.length ∧ q=p+8 ∧ sf_le_value (source xs) p 8 = (v : Int) by
        unfold sf_prefix;simp [len] <;> first | grind only | omega]
      by_cases enough : p+8≤e
      · have h := littleSource xs p 8 (by omega)
        change sf_le_value (source xs) p 8 = _ at h
        rw [if_pos enough,h,packedLittle xs p 8 (by decide)]
        have max := littleBound xs p 8
        simp only [Option.some.injEq,Prod.mk.injEq,Int.ofNat_inj]
        omega
      · rw [if_neg enough];simp;omega
    | true =>
      simp only [if_true]
      rw [machineDecode _ _ _ _ _ (by decide)]
      rw [show sf_prefix (source xs) p q true v ↔ p<q ∧ q≤xs.length ∧
          (q:Int)=(p:Int)+sf_groups v ∧ sf_var_bytes (source xs) p v by
        unfold sf_prefix;simp [len] <;> first | grind only | omega]
      constructor
      · intro result
        cases dec : decode (rd xs) 0 p (e-p) with
        | none => simp [dec] at result
        | some pair =>
          obtain ⟨val,w⟩ := pair
          simp [dec] at result
          obtain ⟨rfl,rfl⟩ := result
          obtain ⟨code,size,max,_⟩ := sound _ _ _ _ _ _ (by decide) dec
          have pos := positiveWidth code
          obtain ⟨valid,groups⟩ := codeSigned xs code (by omega)
          change val≤18446744073709551615 at max
          exact ⟨by omega,fit.2,by omega,by omega,by omega,by omega,valid⟩
      · rintro ⟨qEnd,_,max,_,_,next,encoded⟩
        obtain ⟨w,code,grp⟩ := signedCode xs p v encoded
        have ok := complete (rd xs) 0 p v w code (e-p) (by omega) (by decide)
          (show v≤18446744073709551615 by omega) (by simp)
        simp [ok,show p+w=q by omega]
  · rw [if_neg fit]
    unfold sf_prefix
    simp only [len,reduceCtorEq,false_iff]
    omega

noncomputable def valueAt (xs : List B) (p : Nat) (n : Int) (compact : Bool) :=
  if compact then sf_low_groups (source xs) p n else sf_le_value (source xs) p n

theorem candidateReply (xs : List B) (p e : Nat) (n : Int) (compact child : Bool)
    (fit : e≤xs.length ∧ 1≤n ∧ (p:Int)+n≤e)
    (accepted : sf_accepts_prefix (source xs) p e n compact 18446744073709551615 child) :
    let value := valueAt xs p n compact
    getPrefix xs p e compact=some (value.toNat,p+n.toNat) ∧ (value.toNat:Int)=value ∧
      (child=true → p+n.toNat+value.toNat≤e) := by
  let value := valueAt xs p n compact
  change (value≤18446744073709551615 ∧ (¬child=true ∨ (p:Int)+n+value≤e)) ∧
      sf_prefix (source xs) p ((p:Int)+n) compact value at accepted
  have nonneg := accepted.2.1.2
  have nw : ((p+n.toNat : Nat):Int)=(p:Int)+n := by omega
  have vv : (value.toNat:Int)=value := by omega
  refine ⟨(prefixGraph xs p e value.toNat (p+n.toNat) compact).mpr ⟨by omega,fit.1,by omega,?_⟩,vv,?_⟩
  · rw [nw,vv];exact accepted.2
  · intro valid
    change p+n.toNat+value.toNat≤e
    have inside := accepted.1.2.resolve_left (by simp [valid]);omega

theorem rejected (xs : List B) (p e : Nat) (compact : Bool) (miss : getPrefix xs p e compact=none) :
    ¬sf_has_prefix (source xs) p e compact 18446744073709551615 false := by
  rintro ⟨bounds,n,range,le,accepted⟩
  rw [len] at bounds
  have ok := candidateReply xs p e n compact false (by omega) accepted
  obtain ⟨someResult,_,_⟩ := ok
  rw [miss] at someResult
  contradiction

theorem encodedText (xs : List B) (p e : Nat) (compact : Bool) (n : Int)
    (fit : e≤xs.length ∧ 1≤n ∧ (p:Int)+n≤e) (text : sf_text_at (source xs) p e n compact) :
    ∃ v q, getPrefix xs p e compact=some (v,q) ∧ q+v≤e ∧
      MakotoPkg.m_simdutf8.sf_accepts (source xs) q (q+v : Nat) := by
  obtain ⟨ok,utf⟩ := text
  let v := valueAt xs p n compact
  obtain ⟨reply,eq,inside⟩ := candidateReply xs p e n compact true fit ok
  change MakotoPkg.m_simdutf8.sf_accepts (source xs) ((p:Int)+n) ((p:Int)+n+v) at utf
  refine ⟨v.toNat,p+n.toNat,reply,inside rfl,?_⟩
  have next : ((p+n.toNat : Nat):Int)=(p:Int)+n := by omega
  have last : ((p+n.toNat+v.toNat : Nat):Int)=(p:Int)+n+v := by rw [Int.natCast_add,next,eq]
  rwa [next,last]

end Norito.Release.PrefixResult
