import DataWorkspaceModel

/-! Recover the equations of both workspace functions for every interpretation
    satisfying the recognized definitions, without unfolding the recursive
    interpretation or assuming its uniqueness. -/
namespace Makoto.S1.Raw.Full.Goal.WorkspaceModel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def add8 (a b : Int) := (a + b) % 256
def read8 (s : Image) (n : Int) := nth (.int 0) s.children n
def write8 (s : Image) (n : Int) :=
  Image.node .list (replace s.children n (.int (add8 n 1)))

structure Equations [Meaning] : Prop where
  add : ∀ a b, Meaning.value 0 [a,b] = .int (add8 a.num b.num)
  base : ∀ s, Meaning.value 1 [s,.int 0] = .int (add8 (read8 s 0).num 1)
  step : ∀ s (i : Image), i ≠ .int 0 →
    Meaning.value 1 [s,i] =
      Meaning.value 0 [Meaning.value 0 [read8 s i.num,
        Meaning.value 1 [write8 s i.num,.int (i.num - 1)]],.int (add8 i.num 1)]

namespace Body
-- The clauses below are definitionally checked against 'recognized' in 'equations'.
private def addition : Spec → Bool
  | ⟨.Machine .AddWrap .U8 [⟨.Local 0,.Int .U8,_⟩,⟨.Local 1,.Int .U8,_⟩],.Int .U8,_⟩ => true
  | _ => false

private def offset : Spec → Bool
  | ⟨.Machine .AddWrap .U8 [⟨.Machine .Cast .U8 [⟨.Local 1,.MathInt,_⟩],.Int .U8,_⟩,
      ⟨.Int "1",.Int .U8,_⟩],.Int .U8,_⟩ => true
  | _ => false

private def start : Spec → Bool
  | ⟨.Machine .AddWrap .U8 [⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U8),_⟩ ⟨.Int "0",.MathInt,_⟩,.Int .U8,_⟩,
      ⟨.Int "1",.Int .U8,_⟩],.Int .U8,_⟩ => true
  | _ => false

private def recursive : Spec → Bool
  | ⟨.Call 1 [⟨.SeqUpdate ⟨.Local 0,.Seq (.Int .U8),_⟩ ⟨.Local 1,.MathInt,_⟩ x,.Seq (.Int .U8),_⟩,
      ⟨.Binary .Sub ⟨.Local 1,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩],.Int .U8,_⟩ => offset x
  | _ => false

private def combine : Spec → Bool
  | ⟨.Call 0 [⟨.Call 0 [⟨.SeqIndex ⟨.Local 0,.Seq (.Int .U8),_⟩ ⟨.Local 1,.MathInt,_⟩,.Int .U8,_⟩,
      recCall],.Int .U8,_⟩,x],.Int .U8,_⟩ => recursive recCall && offset x
  | _ => false

private def sum : Spec → Bool
  | ⟨.If ⟨.Binary .Eq ⟨.Local 1,.MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩
      base step,.Int .U8,_⟩ => start base && combine step
  | _ => false

variable {p : Program} {e : Spec} {f : SpecFn}
private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem byte : isBool p (.Int .U8) = false := rfl
private theorem word (a b : Int) : wordMean .AddWrap .U8 a b = add8 a b := rfl

variable [m : Meaning]

private theorem additionEq (v : View) (ok : addition e = true) :
    mean p v e = .int (add8 (v.cur 0).num (v.cur 1).num) := by
  unfold addition at ok
  split at ok <;> try contradiction
  simp only [mean,word]

private theorem offsetEq (v : View) (ok : offset e = true) :
    mean p v e = .int (add8 (v.cur 1).num 1) := by
  unfold offset at ok
  split at ok <;> try contradiction
  simp only [mean,word,if_true,one,Option.getD_some,Image.numInt]

private theorem startEq (v : View) (ok : start e = true) :
    mean p v e = .int (add8 (read8 (v.cur 0) 0).num 1) := by
  unfold start at ok
  split at ok <;> try contradiction
  simp only [mean,word,one,zero,Option.getD_some,Image.numInt]
  rfl

private theorem recursiveEq (v : View) (ok : recursive e = true) :
    mean p v e =
      Meaning.value 1 [write8 (v.cur 0) (v.cur 1).num,.int ((v.cur 1).num-1)] := by
  unfold recursive at ok
  split at ok <;> try contradiction
  simp only [mean,means,byte,Bool.false_eq_true,if_false,offsetEq v ok,one,Option.getD_some]
  rfl

private theorem combineEq (v : View) (ok : combine e = true) :
    mean p v e = Meaning.value 0 [Meaning.value 0 [read8 (v.cur 0) (v.cur 1).num,
      Meaning.value 1 [write8 (v.cur 0) (v.cur 1).num,.int ((v.cur 1).num-1)]],
      .int (add8 (v.cur 1).num 1)] := by
  unfold combine at ok
  split at ok <;> try contradiction
  obtain ⟨recCall,x⟩ := Bool.and_eq_true_iff.mp ok
  simp only [mean,means,byte,Bool.false_eq_true,if_false,recursiveEq v recCall,offsetEq v x]
  rfl

private theorem sumEq (v : View) (ok : sum e = true) :
    mean p v e = either (v.cur 1 = .int 0) (.int (add8 (read8 (v.cur 0) 0).num 1))
      (Meaning.value 0 [Meaning.value 0 [read8 (v.cur 0) (v.cur 1).num,
        Meaning.value 1 [write8 (v.cur 0) (v.cur 1).num,.int ((v.cur 1).num-1)]],
        .int (add8 (v.cur 1).num 1)]) := by
  unfold sum at ok
  split at ok <;> try contradiction
  obtain ⟨base,step⟩ := Bool.and_eq_true_iff.mp ok
  have math : isBool p .MathInt = false := rfl
  simp only [mean,meanBinary,math,zero,Option.getD_some,Bool.false_eq_true,if_false,judgedYes,
    startEq v base,combineEq v step]

theorem equations (ok : recognized p = true) (follows : Follows p m) : Equations := by
  unfold recognized at ok
  split at ok <;> try contradiction
  rename_i f g both
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fp,_,gp,_⟩,add⟩,recSum⟩ := ok
  have a : addition f.body = true := add
  have b : sum g.body = true := recSum
  constructor
  · intro x y
    rw [(follows 0 f _ (by rw [both]; rfl)).1,additionEq _ a]
    simp [View.given,fp,List.lookup_cons]
  · intro s
    rw [(follows 1 g _ (by rw [both]; rfl)).1,sumEq _ b]
    simp [View.given,gp,List.lookup_cons,either]
  · intro s i ne
    rw [(follows 1 g _ (by rw [both]; rfl)).1,sumEq _ b]
    simp [View.given,gp,List.lookup_cons,either,ne]
end Body
end Makoto.S1.Raw.Full.Goal.WorkspaceModel
