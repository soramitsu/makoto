import DataGoalMeaning

/-! The two workspace specification functions, including the recursive
    equation at negative indices. The interpretation must satisfy the body
    on every list of arguments, even outside the function precondition. -/
namespace Makoto.S1.Raw.Full.Goal.WorkspaceModel
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def plus (a b : Int) : Int := (a+b) % 256
private def prior (xs : List Image) (i : Int) := (nth (.int 0) xs i).num
private def fresh (xs : List Image) (i : Int) := replace xs i (.int (plus i 1))

/-- On the nonnegative indices the equation recurs on a smaller index. -/
private def above : Nat → List Image → Int
  | 0,xs => plus (prior xs 0) 1
  | n+1,xs => plus (plus (prior xs (n+1)) (above n (fresh xs (n+1)))) (plus (n+1) 1)

/-- At index `-(k+1)` the read gives zero and the new byte is `-k`
    modulo 256. Choose zero at -1 and solve backwards for the next
    negative index. This construction does not assert uniqueness. -/
private def below : Nat → Int
  | 0 => 0
  | k+1 => plus (below k) k

private def total (xs : List Image) : Int → Int
  | .ofNat n => above n xs
  | .negSucc k => below k

private theorem bounded (k : Nat) : 0 ≤ below k ∧ below k < 256 := by
  cases k with
  | zero => simp [below]
  | succ k =>
    rw [below,plus]
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

/-- This also holds at zero. It covers a malformed argument with numerical
    projection zero that fails the structural equality test in the body. -/
private theorem recurrence (xs : List Image) (i : Int) :
    total xs i = plus (plus (prior xs i) (total (fresh xs i) (i-1))) (plus i 1) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      change plus (prior xs 0) 1 = plus (plus (prior xs 0) 0) (plus 0 1)
      unfold plus
      omega
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by
        change ((n+1 : Nat) : Int) - 1 = n
        omega]
      rfl
  | negSucc k =>
    have neg : ¬ 0 ≤ Int.negSucc k := by omega
    have read : prior xs (.negSucc k) = 0 := by simp [prior,nth,neg]
    rw [read]
    change below k = plus (plus 0 (plus (below k) k)) (plus (.negSucc k) 1)
    have h := bounded k
    unfold plus
    omega

private def arg (args : List Image) (i : Nat) : Image := (args[i]?).getD .unit
private def val : Nat → List Image → Image
  | 0,args => .int (plus (arg args 0).num (arg args 1).num)
  | 1,args => .int (total (arg args 0).children (arg args 1).num)
  | _,_ => .unit

@[reducible] def model : Meaning := ⟨val,fun i args => (val i args).yes⟩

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

/-- Check the actual definitions, including both parameter lists and all
    references to the function indices. Spans and names are immaterial. -/
def recognized (p : Program) : Bool :=
  match p.specFns with
  | [f,g] => decide (f.params = [0,1] ∧ f.ret = .Int .U8 ∧ g.params = [0,1] ∧ g.ret = .Int .U8) &&
      addition f.body && sum g.body
  | _ => false

variable {p : Program} {e : Spec} {f : SpecFn}
private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem byte : isBool p (.Int .U8) = false := rfl
private theorem word (a b : Int) : wordMean .AddWrap .U8 a b = plus a b := rfl

private theorem given (fp : f.params = [0,1]) (args : List Image) :
    (View.given f args).cur 0 = arg args 0 ∧ (View.given f args).cur 1 = arg args 1 := by
  match args with
  | [] | [_] | _::_::_ => simp [View.given,fp,arg,List.lookup_cons]

section
local instance : Meaning := model

private theorem additionEq (v : View) (ok : addition e = true) :
    mean p v e = .int (plus (v.cur 0).num (v.cur 1).num) := by
  unfold addition at ok
  split at ok <;> try contradiction
  simp only [mean,word]

private theorem offsetEq (v : View) (ok : offset e = true) :
    mean p v e = .int (plus (v.cur 1).num 1) := by
  unfold offset at ok
  split at ok <;> try contradiction
  simp only [mean,word,if_true,one,Option.getD_some,Image.numInt]

private theorem startEq (v : View) (ok : start e = true) :
    mean p v e = .int (plus (prior (v.cur 0).children 0) 1) := by
  unfold start at ok
  split at ok <;> try contradiction
  simp only [mean,word,one,zero,Option.getD_some,Image.numInt]
  rfl

private theorem recursiveEq (v : View) (ok : recursive e = true) :
    mean p v e =
      .int (total (fresh (v.cur 0).children (v.cur 1).num) ((v.cur 1).num-1)) := by
  unfold recursive at ok
  split at ok <;> try contradiction
  simp only [mean,means,byte,Bool.false_eq_true,if_false,offsetEq v ok,one,Option.getD_some]
  rfl

private theorem combineEq (v : View) (ok : combine e = true) :
    mean p v e = .int (total (v.cur 0).children (v.cur 1).num) := by
  unfold combine at ok
  split at ok <;> try contradiction
  obtain ⟨recCall,x⟩ := Bool.and_eq_true_iff.mp ok
  simp only [mean,means,byte,Bool.false_eq_true,if_false,recursiveEq v recCall,offsetEq v x]
  rw [recurrence (v.cur 0).children (v.cur 1).num]
  rfl

private theorem sumEq (v : View) (ok : sum e = true) :
    mean p v e = .int (total (v.cur 0).children (v.cur 1).num) := by
  unfold sum at ok
  split at ok <;> try contradiction
  obtain ⟨base,step⟩ := Bool.and_eq_true_iff.mp ok
  have math : isBool p .MathInt = false := rfl
  simp only [mean,meanBinary,math,zero,Option.getD_some,Bool.false_eq_true,if_false,judgedYes,
    startEq v base,combineEq v step]
  unfold either
  split
  · rename_i eq
    rw [eq]
    rfl
  · rfl
end

theorem follows (ok : recognized p = true) : Follows p model := by
  intro i fn args at'
  unfold recognized at ok
  split at ok <;> try contradiction
  rename_i f g both
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fp,_,gp,_⟩,add⟩,recSum⟩ := ok
  suffices same : val i args = @mean model p (.given fn args) fn.body from
    ⟨same,iff_of_eq (congrArg Image.yes same)⟩
  rw [both] at at'
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at at'
    subst fn
    rw [additionEq _ add,(given fp args).1,(given fp args).2]
    rfl
  | 1 =>
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at at'
    subst fn
    rw [sumEq _ recSum,(given gp args).1,(given gp args).2]
    rfl
  | _+2 => simp at at'

#print axioms follows
end Makoto.S1.Raw.Full.Goal.WorkspaceModel
