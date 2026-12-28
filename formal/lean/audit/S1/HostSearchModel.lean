import HostHeapContracts
import DataGoalMeaning

/-! The order predicate used by binary search. Both integer quantifiers
    use the checked sequence length and the second starts at the first. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def elem (d : Image) (i : Int) := nth (.int 0) d.children i
def Ordered (d : Image) := ∀ i : Int, 0 ≤ i → i < d.children.length →
  ∀ j : Int, i ≤ j → j < d.children.length → (elem d i).num ≤ (elem d j).num

def Exact [Meaning] := ∀ d : Image, Meaning.truth 0 [d] ↔ Ordered d

def sortedBody : Spec → Bool
  | ⟨.Forall [
      ⟨0,_,.MathInt,some (⟨.Int "0",.MathInt,_⟩,⟨.SeqLen ⟨.Local 0,.Seq (.Int .U32),_⟩,.MathInt,_⟩)⟩,
      ⟨1,_,.MathInt,some (⟨.Bound 0,.MathInt,_⟩,⟨.SeqLen ⟨.Local 0,.Seq (.Int .U32),_⟩,.MathInt,_⟩)⟩]
      ⟨.Binary .Le
        ⟨.Lift ⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U32),_⟩ ⟨.Bound 0,.MathInt,_⟩,.Int .U32,_⟩,.MathInt,_⟩
        ⟨.Lift ⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U32),_⟩ ⟨.Bound 1,.MathInt,_⟩,.Int .U32,_⟩,.MathInt,_⟩,
        .Bool,_⟩,.Bool,_⟩ => true
  | _ => false

def recognized (p : Schema.Program) : Bool :=
  p.lemmas.isEmpty && grounded p (fun _ => 0) && match p.specFns with
  | [f] => decide (f.params = [0] ∧ f.ret = .Bool ∧ f.requires = []) && sortedBody f.body
  | _ => false

variable {p : Schema.Program}

private theorem sorted [Meaning] (v : View) {e : Spec} (ok : sortedBody e = true) :
    (mean p v e).yes ↔ Ordered (v.cur 0) := by
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have le (x y : Image) (b : Bool) : meanBinary .Le b x y = judged (x.num ≤ y.num) := rfl
  unfold sortedBody at ok
  split at ok
  · simp only [mean,spread,judgedYes,zero,Option.getD_some,View.bind,Image.int,Image.num,
      le,ite_true,ite_false,show (0 : Nat) ≠ 1 by decide]
    rfl
  · contradiction

theorem exactModel [m : Meaning] (ok : recognized p = true) (eqs : Follows p m) : Exact := by
  unfold recognized at ok
  have ok := (Bool.and_eq_true_iff.mp ok).2
  split at ok
  · rename_i f fn
    obtain ⟨params,body⟩ := Bool.and_eq_true_iff.mp ok
    have h := (of_decide_eq_true params).1
    intro d
    rw [(eqs 0 f [d] (by simp [fn])).2,sorted _ body]
    simp only [View.given,h]
    rfl
  · contradiction

theorem existsModel (ok : recognized p = true) : ∃ m, Follows p m :=
  ⟨meaning p (fun _ => 0),meaningFollows (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2⟩

end Makoto.S1.Raw.Full.Goal.Search
