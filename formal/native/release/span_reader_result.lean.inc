import PrefixString
import SpanReadSigned
set_option maxRecDepth 16000
namespace Norito.Release.SpanRead
open PrefixResult PrefixString Utf8Pack MakotoPkg.m_payload
noncomputable section
open Classical

def rows : Array Nat := #OBSERVED_ROWS

def row (k l : Fin 3) (compact tag : Bool) (rel : Fin 3) : Nat :=
  rows[((((k.val*3+l.val)*2+compact.toNat)*2+tag.toNat)*3+rel.val)]!

def mode (k l : Fin 3) (compact : Bool) := (row k l compact false 0).testBit 5

theorem selected : ∀ (k l : Fin 3) (b : Bool),
    mode k l b = (if k=0 then b else if k=1 then decide (l.val≠0) else decide (l.val=2)) := by decide

theorem physical : ∀ (k l : Fin 3) (b ok : Bool) (o : Fin 3),
    let r := row k l b ok o
    r.testBit 5=mode k l b ∧ r.testBit 2=(ok && decide (o.val<2)) ∧
    r.testBit 3=r.testBit 2 ∧ r.testBit 4=r.testBit 2 := by decide

def getSpan (xs : List B) (p e : Nat) (compact : Bool) : Answer :=
  (getPrefix xs p e compact).bind fun (v,q) => if q+v≤e then some (q,q+v) else none

def shape (xs : List B) (p e : Nat) (compact : Bool) : Answer → Prop
  | none => ¬sf_has_prefix (source xs) p e compact 18446744073709551615 true
  | some (q,last) => p<q ∧ q≤last ∧ last≤e ∧ e≤xs.length ∧
        sf_prefix (source xs) p q compact ((last : Int)-q)

theorem shaped (xs : List B) (p e : Nat) (compact : Bool) : shape xs p e compact (getSpan xs p e compact) := by
  have failed (h : getSpan xs p e compact=none) : shape xs p e compact none := by
    rintro ⟨bounds,n,range,within,accepted⟩
    rw [len] at bounds
    obtain ⟨hit,_,room⟩ := candidateReply xs p e n compact true (by omega) accepted
    simp [getSpan,hit,room rfl] at h
  cases pre : getPrefix xs p e compact with
  | none =>
    have h : getSpan xs p e compact=none := by simp [getSpan,pre]
    rw [h];exact failed h
  | some pair =>
    obtain ⟨v,q⟩ := pair
    by_cases fits : q+v≤e
    · have h : getSpan xs p e compact=some (q,q+v) := by simp [getSpan,pre,fits]
      rw [h]
      obtain ⟨_,end_,_,pref⟩ := (prefixGraph xs p e v q compact).mp pre
      have positive := pref.1.1.2.1
      refine ⟨by omega,by omega,fits,end_,?_⟩
      change sf_prefix _ _ _ _ (((q+v : Nat) : Int)-q)
      rwa [show ((q+v : Nat) : Int)-q = v by omega]
    · have h : getSpan xs p e compact=none := by simp [getSpan,pre,fits]
      rw [h];exact failed h

def post (k l : Fin 3) (b : Bool) (xs : List B) (p e : Nat) (ans : Answer) : Prop :=
  if k=0 then SpanReadSigned.spanPost (source xs) p e (first ans) (second ans) b ans.isSome
  else if k=1 then SpanReadSigned.fieldPost (source xs) p e (first ans) (second ans) l ans.isSome
  else SpanReadSigned.bytesPost (source xs) p e (first ans) (second ans) l ans.isSome

theorem signed (k l : Fin 3) (b : Bool) (xs : List B) (p e : Nat) :
    post k l b xs p e (getSpan xs p e (mode k l b)) := by
  let a := getSpan xs p e (mode k l b)
  change post k l b xs p e a
  have good : shape xs p e (mode k l b) a := shaped ..
  rw [selected] at good
  cases h : a with
  | none =>
    rw [h] at good
    unfold post
    split <;> rename_i fixed
    · simpa [shape,fixed,SpanReadSigned.spanPost] using good
    · split <;> rename_i field
      · simpa [shape,fixed,field,SpanReadSigned.fieldPost] using good
      · simpa [shape,fixed,field,SpanReadSigned.bytesPost] using good
  | some pair =>
    rw [h] at good
    obtain ⟨q,last⟩ := pair
    obtain ⟨start,line,finish_,outer,pref⟩ := good
    unfold post
    split <;> rename_i private_
    · simp only [private_,if_true] at pref
      change (((p:Int)<q ∧ (q:Int)≤last ∧ (last:Int)≤e ∧ (e:Int)≤Makoto.Seq.len (source xs))) ∧ _
      rw [len]
      exact ⟨by omega,pref⟩
    · split <;> rename_i field
      · simp only [field,if_true] at pref
        change ((((p:Int)<q ∧ (q:Int)≤last ∧ (last:Int)≤e) ∧ (e:Int)≤Makoto.Seq.len (source xs))) ∧ _
        rw [len]
        exact ⟨⟨by omega,by omega⟩,pref⟩
      · simp only [private_,field,if_false] at pref
        change ((((p:Int)<q ∧ (q:Int)≤last ∧ (last:Int)≤e) ∧ (e:Int)≤Makoto.Seq.len (source xs))) ∧ _
        rw [len]
        exact ⟨⟨by omega,by omega⟩,pref⟩

def raw (k l : Fin 3) (b : Bool) (stop : W) (a : Answer) : BitVec 192 :=
  let q := word (second a)
  let v := word (first a)
  let r := row k l b a.isSome (Utf8Callers.order v (stop-q))
  Utf8Callers.readReply r q (q+v)

theorem record (k l : Fin 3) (b : Bool) (xs : List B) (pos stop : W) :
    let m := mode k l b
    raw k l b stop (PrefixNative.entry xs pos.toNat stop.toNat m) =
      PrefixPhysical.record (getSpan xs pos.toNat stop.toNat m) := by
  dsimp only
  rw [PrefixNative.entryLink]
  let m := mode k l b
  cases h : getPrefix xs pos.toNat stop.toNat m with
  | none =>
    change raw k l b stop none = PrefixPhysical.record (getSpan xs pos.toNat stop.toNat m)
    simp only [getSpan,h,Option.bind_none,PrefixPhysical.record]
    have ⟨_,tag,first_,second_⟩ := physical k l b false (Utf8Callers.order 0 (stop-0))
    change Utf8Callers.readReply (row k l b false (Utf8Callers.order 0 (stop-0))) 0 (0+0) = 0
    simp only [Utf8Callers.readReply,first_,second_,tag,Bool.false_and,Bool.false_eq_true,if_false];rfl
  | some pair =>
    obtain ⟨v,q⟩ := pair
    have ⟨left,_,max,_⟩ := (prefixGraph _ _ _ _ _ _).mp h
    have limit := stop.isLt
    have qNat : (word q).toNat=q := Nat.mod_eq_of_lt (by omega)
    have vNat : (word v).toNat=v := Nat.mod_eq_of_lt max
    have qle : word q ≤ stop := by change (word q).toNat≤stop.toNat;omega
    have diff := BitVec.toNat_sub_of_le qle
    have room : word v≤stop-word q ↔ q+v≤stop.toNat := by
      change (word v).toNat≤(stop-word q).toNat ↔ _;omega
    let o := Utf8Callers.order (word v) (stop-word q)
    have ⟨_,tag,first_,second_⟩ := physical k l b true o
    change Utf8Callers.readReply (row k l b true o) (word q) (word q+word v) =
      PrefixPhysical.record (getSpan xs pos.toNat stop.toNat m)
    simp only [Utf8Callers.readReply,first_,second_,tag,Bool.true_and,decide_eq_true_eq,getSpan,h,Option.bind_some]
    have chosen : o.val<2 ↔ q+v≤stop.toNat := (Utf8Callers.comparison ..).trans room
    simp only [chosen]
    by_cases fits : q+v≤stop.toNat
    · simp only [fits,if_true,PrefixPhysical.record]
      have total := BitVec.toNat_add_of_lt (x:=word q) (y:=word v) (by omega)
      have combined : word q + word v = BitVec.ofNat 64 (q+v) := by
        apply BitVec.eq_of_toNat_eq
        rw [total,qNat,vNat]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [combined];rfl
    · simp only [fits,if_false,PrefixPhysical.record];rfl

/-- The caller and prefix helper allocate 64 and 16 private stack bytes. -/
theorem verified (k l : Fin 3) (b : Bool) (heap scratch : PrefixPhysical.Heap)
    (base cap pos stop dst stack : W)
    (separate : base.toNat+cap.toNat≤dst.toNat ∨ dst.toNat+24≤base.toNat)
    (private_ : base.toNat+cap.toNat≤stack.toNat ∨ stack.toNat+80≤base.toNat) :
    let xs := Utf8Complete.memory heap base cap
    let m := mode k l b
    let a := getSpan xs pos.toNat stop.toNat m
    let bytes := raw k l b stop (PrefixNative.entry xs pos.toNat stop.toNat m)
    let after := PrefixPhysical.written heap scratch dst.toNat stack.toNat 80 bytes
    post k l b xs pos.toNat stop.toNat a ∧ bytes=PrefixPhysical.record a ∧
    (∀ i<24, after (dst.toNat+i)=PrefixPhysical.byte (PrefixPhysical.record a) i) ∧
    (∀ i<cap.toNat, after (base.toNat+i)=heap (base.toNat+i)) ∧
    ∀ p,(p<dst.toNat ∨ dst.toNat+24≤p) → (p<stack.toNat ∨ stack.toNat+80≤p) → after p=heap p := by
  dsimp only
  rw [record]
  exact ⟨signed ..,rfl,fun _ hi => PrefixPhysical.destination _ _ _ _ _ _ hi,
    fun _ hi => PrefixPhysical.outside _ _ _ _ _ _ (by omega) (by omega),
    fun _ => PrefixPhysical.outside _ _ _ _ _ _⟩

end
open Lean in
run_cmd do
  let fixed ← collectAxioms ``PrefixImage.releaseFixedValue
  for ax in ← collectAxioms ``verified do
    unless fixed.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected span reader axiom {ax}"
#print axioms verified
end Norito.Release.SpanRead
