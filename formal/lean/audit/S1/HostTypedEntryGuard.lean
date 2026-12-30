import HostTypedEntryDecision

/-! Read the two guards in Pair. The length test must precede the
    element test. The latter is meaningful only for actual children. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
open Schema HostLive EchoLock Goal.Package
open Specifications.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

variable {p : Schema.Program} {m : Meaning} {w : View} {v : Value}
    {e a b : Spec} {x y : Int} {j : Nat} {c : Clause} {s : Span}


variable {f : Func} {args : List Value} {i : Nat} {ids : List Nat}
    {cs : List Clause} {z : Image}


namespace PairInput

def lengthTest (i n : Nat) : Spec → Bool
  | ⟨.Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local k,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,.MathInt,_⟩
      ⟨.Int t,.MathInt,_⟩,.Bool,_⟩ => decide (k = i ∧ t.toInt? = some (Int.ofNat n))
  | _ => false

def firstTest (i : Nat) : Spec → Bool
  | ⟨.Binary .Eq ⟨.SeqIndex ⟨.View ⟨.Local k,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩
      ⟨.Int j,.MathInt,_⟩,.Int .U8,_⟩ ⟨.Int t,.Int .U8,_⟩,.Bool,_⟩ =>
    decide (k = i ∧ j.toInt? = some 0 ∧ t.toInt? = some 0)
  | _ => false

def both (l r : Spec → Bool) : Spec → Bool
  | ⟨.Binary .And a b,.Bool,_⟩ => l a && r b
  | _ => false

def sizes := both (fun e => lengthTest 0 4 e) (fun e => lengthTest 1 3 e)
def heads := both (firstTest 0) (firstTest 1)

def scan : List Clause → Bool
  | [a,b] => sizes a.prop && heads b.prop
  | _ => false

variable {n : Nat} {d : Image}

theorem length (ok : lengthTest i n e = true) :
    @mean m p w e = judged ((w.cur i).children.length = n) ∧ Refinements.ordinary e = true := by
  unfold lengthTest at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,h⟩ := of_decide_eq_true ok
  simp [mean,meanBinary,isBool,Static.strip,h,Image.int,Refinements.ordinary]
  omega

theorem first (ok : firstTest i e = true) (found : (w.cur i).children[0]? = some d) :
    @mean m p w e = judged (d = .int 0) ∧ Refinements.ordinary e = true := by
  unfold firstTest at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,h,k⟩ := of_decide_eq_true ok
  simp [mean,meanBinary,isBool,Static.strip,h,k,nth,Image.num,found,Refinements.ordinary]

theorem joined {l r : Spec → Bool} {A B : Prop} (ok : both l r e = true)
    (left : ∀ u, l u = true → @mean m p w u = judged A ∧ Refinements.ordinary u = true)
    (right : ∀ u, r u = true → @mean m p w u = judged B ∧ Refinements.ordinary u = true) :
    @mean m p w e = judged (A ∧ B) ∧ Refinements.ordinary e = true := by
  unfold both at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨la,oa⟩ := left _ a
  obtain ⟨lb,ob⟩ := right _ b
  simp [mean,meanBinary,la,lb,judgedYes,Refinements.ordinary,oa,ob]

#print axioms length
#print axioms first
#print axioms joined
end PairInput
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Exposed
