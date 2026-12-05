import TaggedReader
import TaggedRows
namespace Norito.Release.TaggedReadBytes
open Utf8Pack PrefixResult TaggedRows TaggedReader

private theorem action : ∀ (bounded opt : Bool) (t : Fin 3) (pr fits : Bool),
    readRow bounded opt t pr fits % 4 =
    (if bounded && t.val<2 then (if opt && t.val=0 then 1 else if pr && fits then 2 else 0) else 0) := by decide +kernel

def rowResult (p tag : Nat) (pref : Answer) (row : Nat) : Option Span :=
  if row%4=1 then some ⟨0,p+1,p+1⟩ else if row%4=2 then
    pref.map fun (count,q) => ⟨tag,q,q+count⟩ else none

def countFits (pref : Answer) (stop : W) : Bool :=
  let (count,q) := pref.getD (0,0)
  decide ((BitVec.ofNat 64 count) ≤ stop - BitVec.ofNat 64 q)

def observed (xs : List B) (p stop : W) (layout : Fin 3) (opt : Bool) :=
  let pref := PrefixNative.entry xs (p+1).toNat stop.toNat (decide (layout.val≠0))
  let tag := rd xs p.toNat
  let row := readRow (decide (p.toNat<stop.toNat ∧ stop.toNat≤xs.length)) opt (byteClass tag)
    pref.isSome (countFits pref stop)
  rowResult p.toNat tag pref row

theorem linked (xs : List B) (p e : W) (layout : Fin 3) (opt : Bool) :
    observed xs p e layout opt = entry xs p.toNat e.toNat (decide (layout.val≠0)) opt := by
  unfold observed entry
  dsimp only
  simp only [rowResult,action,byteClass]
  simp only [PrefixNative.entryLink]
  have classed : min 2 (rd xs p.toNat)<2 ↔ rd xs p.toNat≤1 := by omega
  have zero : min 2 (rd xs p.toNat)=0 ↔ rd xs p.toNat=0 := by omega
  simp only [Bool.and_eq_true,decide_eq_true_eq,classed,zero]
  by_cases valid : p.toNat<e.toNat ∧ e.toNat≤xs.length ∧ rd xs p.toNat≤1
  · have lim := e.isLt
    have next : (p+1).toNat=p.toNat+1 := BitVec.toNat_add_of_lt (by simp; omega)
    rw [next]
    have pair : (p.toNat<e.toNat ∧ e.toNat≤xs.length) ∧ rd xs p.toNat≤1 := by omega
    simp only [if_pos valid,if_pos pair]
    by_cases absent : opt=true ∧ rd xs p.toNat=0
    · simp [absent]
    · simp only [if_neg absent]
      cases eq : getPrefix xs (p.toNat+1) e.toNat (decide (layout.val≠0)) with
      | none => simp [fromPrefix]
      | some pair =>
        obtain ⟨v,q⟩ := pair
        have graph := (prefixGraph xs (p.toNat+1) e.toNat v q _).mp eq
        have max := e.isLt
        have le : BitVec.ofNat 64 q≤e := by
          change q%2^64≤e.toNat
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have diff := BitVec.toNat_sub_of_le le
        have fits : countFits (some (v,q)) e = true ↔ q+v≤e.toNat := by
          change decide (_≤_) = true ↔ _
          rw [decide_eq_true_eq]
          change (BitVec.ofNat 64 v).toNat ≤ (e-BitVec.ofNat 64 q).toNat ↔ _
          rw [diff,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt graph.2.2.1,Nat.mod_eq_of_lt (by omega)]
          omega
        by_cases room : q+v≤e.toNat <;> simp [fromPrefix,fits,room]
  · have pair : ¬((p.toNat<e.toNat ∧ e.toNat≤xs.length) ∧ rd xs p.toNat≤1) := by omega
    simp [valid,pair]

/-- Four little-endian words, including the high seven bytes of the two discriminants. -/
def resultByte (ans : Option Span) (i : Nat) : B :=
  let r := ans.getD {}
  let w : W := match i/8 with
    | 0 => BitVec.ofNat 64 ans.isSome.toNat
    | 1 => BitVec.ofNat 64 r.tag
    | 2 => BitVec.ofNat 64 r.start
    | _ => BitVec.ofNat 64 r.stop
  (w >>> (8*(i%8))).setWidth 8

def returned (h scratch : PrefixPhysical.Heap) (dst stack space : Nat) (ans : Option Span) (a : Nat) : B :=
  if dst≤a ∧ a<dst+32 then resultByte ans (a-dst)
  else if stack≤a ∧ a<stack+space then scratch a else h a

theorem verified (h scratch : PrefixPhysical.Heap) (base cap pos stop dst stack : W)
    (space : Nat) (layout : Fin 3) (opt : Bool)
    (inputOutput : base.toNat+cap.toNat≤dst.toNat ∨ dst.toNat+32≤base.toNat)
    (inputPrivate : base.toNat+cap.toNat≤stack.toNat ∨ stack.toNat+space≤base.toNat) :
    let xs := Utf8Complete.memory h base cap
    let out := entry xs pos.toNat stop.toNat (decide (layout.val≠0)) opt
    let actual := observed xs pos stop layout opt
    let r := actual.getD {}
    let after := returned h scratch dst.toNat stack.toNat space actual
    TaggedSigned.get_tagged (source xs) pos.toNat stop.toNat r.tag r.start r.stop (decide (layout.val≠0)) opt actual.isSome ∧
    (∀ i<32, after (dst.toNat+i) = resultByte out i) ∧
    (∀ i<cap.toNat, after (base.toNat+i) = h (base.toNat+i)) ∧
    ∀ a, (a<dst.toNat ∨ dst.toNat+32≤a) → (a<stack.toNat ∨ stack.toNat+space≤a) → after a=h a := by
  dsimp only
  rw [linked]
  refine ⟨signed ..,fun i hi => ?_,fun i hi => ?_,fun a out priv => ?_⟩
  · simp [returned,show dst.toNat+i<dst.toNat+32 by omega]
  · simp only [returned,if_neg (show ¬(dst.toNat≤base.toNat+i ∧ base.toNat+i<dst.toNat+32) by omega),
      if_neg (show ¬(stack.toNat≤base.toNat+i ∧ base.toNat+i<stack.toNat+space) by omega)]
  · simp [returned,show ¬(dst.toNat≤a ∧ a<dst.toNat+32) by omega,show ¬(stack.toNat≤a ∧ a<stack.toNat+space) by omega]

end Norito.Release.TaggedReadBytes
