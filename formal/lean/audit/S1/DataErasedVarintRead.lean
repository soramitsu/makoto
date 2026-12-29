import DataErasedVarintAccepted

/-! Use the read contract's success branch without depending on the
    unspecified value of an unwrap on the other branch. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

attribute [local instance] wire

def success (x : Term) := (Term.tag 3 x).eq (.int 0)
def payload (x : Term) := Term.payload (.Enum 3) 0 0 x

def readFacts (s a e x pos next tmp out other : Term) :=
  let good := success x
  let actual := Term.ite good (payload x) other
  [(ok s a e).imp good,good.imp (pos.eq (plus (stopAt10 s a e) 1)),
   good.imp (actual.eq (read0 s a pos)),next.eq pos,tmp.eq x,out.eq tmp]

structure Read (p : Program) (ρ : Valuation) (out next : Term) (b value : Image) : Prop where
  yes : (success out).holds p ρ
  num : (payload out).val p ρ = value
  advanced : next.val p ρ = b

variable {s a e x pos next tmp out other : Term} {p : Program} {ρ : Valuation} {b u : Image}

theorem read (facts : ∀ t ∈ readFacts s a e x pos next tmp out other, t.holds p ρ)
    (good : Accepted (s.val p ρ).children (a.val p ρ) b (e.val p ρ).num u) :
    Read p ρ out next b u := by
  simp only [readFacts,List.forall_mem_cons,List.not_mem_nil,false_implies,Term.imp,Term.holdsImp,
    Term.holdsEq,holdsOk,plus,Little.add,valRead,Term.valIte,valStop,Term.valBin,
    Term.valInt,Image.numInt,numeric] at facts
  obtain ⟨ok,advance,value,n,t,r,_⟩ := facts
  have hit := ok good.canonical
  have ne := (advance hit).trans good.advance
  have eq := value hit
  rw [if_pos hit,ne] at eq
  exact ⟨by simpa only [success,Term.holdsEq,Term.valTag,r,t] using hit,
    by simpa only [payload,Term.valPayload,r,t] using eq.trans good.correct,n.trans ne⟩

def left (v : Nat → Term) (other : Term) : List Term :=
  (v 14).eq (.int 0) :: (readFacts (v 11) (v 14) (v 13) (v 15) (v 16)
    (v 17) (v 18) (v 19) other ++ readBoth v)

def right (v : Nat → Term) (other : Term) : List Term :=
  (readFacts (v 11) (v 17) (v 13) (v 28) (v 29) (v 30) (v 31) (v 32) other).map
    (success (v 19)).imp

variable {v : Nat → Term} {o : Term}

theorem keyRead (facts : ∀ t ∈ left v other, t.holds p ρ) :
    Read p ρ (v 19) (v 17) ((v 7).val p ρ) (.int (((v 0).val p ρ).num*8)) := by
  simp only [left,List.forall_mem_cons,List.forall_mem_append,Term.holdsEq,Term.valInt] at facts
  obtain ⟨start,actual,source⟩ := facts
  apply read actual
  rw [start]
  exact (accepted source).1

theorem valReadBack (first : ∀ t ∈ left v other, t.holds p ρ)
    (second : ∀ t ∈ right v o, t.holds p ρ) :
    Read p ρ (v 32) (v 30) ((v 13).val p ρ) ((v 1).val p ρ) := by
  have hit := keyRead first
  simp only [left,List.forall_mem_cons,List.forall_mem_append] at first
  simp only [right,List.forall_mem_map,Term.imp,Term.holdsImp] at second
  apply read (s := v 11) (a := v 17) (e := v 13) (x := v 28) (pos := v 29)
    (tmp := v 31) (other := o) (fun t mem => second t mem hit.yes)
  rw [hit.advanced]
  exact (accepted first.2.2).2

#print axioms read
#print axioms keyRead
#print axioms valReadBack
end Makoto.S1.Raw.Full.Goal.Erased.Varint
