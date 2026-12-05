import PrefixPhysical
import TaggedSigned
namespace Norito.Release.TaggedReader
open Utf8Pack PrefixResult MakotoPkg.m_payload

structure Span where
  tag : Nat := 0
  start : Nat := 0
  stop : Nat := 0
  deriving Inhabited, DecidableEq

def fromPrefix (tag stop : Nat) : Answer → Option Span
  | some (v,q) => if q+v≤stop then some ⟨tag,q,q+v⟩ else none
  | none => none

def entry (xs : List B) (p e : Nat) (mode opt : Bool) : Option Span :=
  let tag := rd xs p
  if p<e ∧ e≤xs.length ∧ tag≤1 then
    if opt ∧ tag=0 then some ⟨0,p+1,p+1⟩ else
    fromPrefix tag e (PrefixNative.entry xs (p+1) e mode)
  else none

private theorem noChild (xs : List B) (p e tag : Nat) (mode : Bool)
    (miss : fromPrefix tag e (getPrefix xs p e mode) = none) :
    ¬sf_has_prefix (source xs) p e mode 18446744073709551615 true := by
  rintro ⟨bounds,n,range,le,accepted⟩
  rw [len] at bounds
  obtain ⟨found,_,fits⟩ := candidateReply xs p e n mode true (by omega) accepted
  rw [found,fromPrefix,if_pos (fits rfl)] at miss
  contradiction

theorem signed (xs : List B) (p e : Nat) (mode opt : Bool) :
    let out := entry xs p e mode opt
    let r := out.getD {}
    TaggedSigned.get_tagged (source xs) p e r.tag r.start r.stop mode opt out.isSome := by
  dsimp only
  unfold entry
  dsimp only
  rw [PrefixNative.entryLink]
  have observed : Makoto.Seq.get (source xs) (p : Int) = (rd xs p : Int) := atSource xs p
  by_cases valid : p<e ∧ e≤xs.length ∧ rd xs p≤1
  · rw [if_pos valid]
    by_cases absent : opt=true ∧ rd xs p=0
    · rw [if_pos absent]
      simp [TaggedSigned.get_tagged,observed,len,absent.1,absent.2] <;> omega
    · rw [if_neg absent]
      cases ans : fromPrefix (rd xs p) e (getPrefix xs (p+1) e mode) with
      | none =>
        have no := noChild _ _ _ _ _ ans
        simp only [Option.isSome_none,TaggedSigned.get_tagged,Bool.false_eq_true,if_false,observed,len]
        exact Or.inr ⟨by cases opt <;> simp_all,by simpa using no⟩
      | some r =>
        cases h : getPrefix xs (p+1) e mode with
        | none => simp [h,fromPrefix] at ans
        | some pair =>
          obtain ⟨v,q⟩ := pair
          rw [h,fromPrefix] at ans
          split at ans
          · rename_i room
            cases ans
            have graph := (prefixGraph xs (p+1) e v q mode).mp h
            have first := graph.2.2.2.1.1.2.1
            have pref := graph.2.2.2
            simp only [Option.getD_some,Option.isSome_some,TaggedSigned.get_tagged,if_true,observed,len]
            have ordinary : ¬(opt=true ∧ (rd xs p : Int)=0) := by simpa using absent
            rw [if_neg ordinary]
            refine ⟨⟨⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩,trivial⟩,?_⟩
            rw [show ((q+v : Nat) : Int) - (q : Int) = v by omega]
            exact pref
          · contradiction
  · rw [if_neg valid]
    simp only [Option.isSome_none,TaggedSigned.get_tagged,Bool.false_eq_true,if_false,observed,len]
    omega

theorem publicResults (xs : List B) (p e : Nat) (mode : Bool) :
    (let o := entry xs p e mode true; let r := o.getD {}
     TaggedSigned.read_option (source xs) p e r.tag r.start r.stop mode true o.isSome) ∧
    (let o := entry xs p e mode false; let r := o.getD {}
     TaggedSigned.read_result (source xs) p e r.tag r.start r.stop mode false o.isSome) := by
  dsimp only
  constructor
  · have h := signed xs p e mode true
    dsimp only at h
    cases eq : (entry xs p e mode true).isSome <;>
      simpa [eq,TaggedSigned.read_option,TaggedSigned.get_tagged,and_assoc,and_comm,and_left_comm] using h
  · have h := signed xs p e mode false
    dsimp only at h
    cases eq : (entry xs p e mode false).isSome <;>
      simpa [eq,TaggedSigned.read_result,TaggedSigned.get_tagged,and_assoc,and_comm,and_left_comm] using h

end Norito.Release.TaggedReader
