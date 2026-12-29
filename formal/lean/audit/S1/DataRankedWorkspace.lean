import DataWorkspaceModel
import DataRankedChain

/-! Extract both equations from the existing Workspace shape check.
    The recursive occurrence always receives a genuine integer and
    a sequence. Its argument may be negative. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Workspace
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Row := List Image
abbrev Total := Row → Int → Int

def plus (a b : Int) : Int := (a + b) % 256
def get (xs : Row) (i : Int) : Int := (nth (.int 0) xs i).num
def put (xs : Row) (i : Int) : Row := replace xs i (.int (plus i 1))
def base (xs : Row) : Int := plus (get xs 0) 1
def step (xs : Row) (i y : Int) : Int := plus (plus (get xs i) y) (plus i 1)
def args (xs : Row) (i : Int) : List Image := [.node .list xs,.int i]
def arg (vs : List Image) (i : Nat) : Image := (vs[i]?).getD .unit

def plusFn (vs : List Image) := Image.int (plus (arg vs 0).num (arg vs 1).num)
def Addition (M : Meaning) := ∀ vs, @Meaning.value M 0 vs = plusFn vs

def total (M : Meaning) (xs : Row) (i : Int) := (@Meaning.value M 1 (args xs i)).num

open Classical in
noncomputable def applyTotal (t : Total) (vs : List Image) : Image :=
  let xs := (arg vs 0).children
  let z := arg vs 1
  .int (if z = .int 0 then base xs else step xs z.num (t (put xs z.num) (z.num-1)))

variable {p : Program} {M : Meaning} {f : SpecFn}

private theorem given (fp : f.params = [0,1]) (vs : List Image) :
    (View.given f vs).cur 0 = arg vs 0 ∧ (View.given f vs).cur 1 = arg vs 1 := by
  match vs with
  | [] | [_] | _::_::_ => simp [View.given,fp,arg,List.lookup_cons]

private theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
private theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
private theorem byte : isBool p (.Int .U8) = false := rfl
private theorem math : isBool p .MathInt = false := rfl
private theorem word (a b : Int) : wordMean .AddWrap .U8 a b = plus a b := rfl

theorem first (ok : WorkspaceModel.recognized p = true) (found : p.specFns[0]? = some f)
    (vs : List Image) : @mean M p (.given f vs) f.body = plusFn vs := by
  unfold WorkspaceModel.recognized at ok
  split at ok <;> try contradiction
  rename_i a b both
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨fp,_,_,_⟩,add⟩,_⟩ := ok
  simp [both] at found
  subst f
  generalize a.body = raw at add ⊢
  conv at add => lhs; whnf
  split at add <;> try contradiction
  simp only [mean,word,(given fp vs).1,(given fp vs).2]
  rfl

theorem second (ok : WorkspaceModel.recognized p = true) (found : p.specFns[1]? = some f)
    (prior : Addition M) (vs : List Image) :
    @mean M p (.given f vs) f.body = applyTotal (total M) vs := by
  unfold WorkspaceModel.recognized at ok
  split at ok <;> try contradiction
  rename_i a b both
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,_,gp,_⟩,_⟩,sum⟩ := ok
  simp [both] at found
  subst f
  generalize b.body = raw at sum ⊢
  conv at sum => lhs; whnf
  split at sum <;> try contradiction
  obtain ⟨start,combine⟩ := Bool.and_eq_true_iff.mp sum
  conv at start => lhs; whnf
  split at start <;> try contradiction
  conv at combine => lhs; whnf
  split at combine <;> try contradiction
  obtain ⟨recCall,add⟩ := Bool.and_eq_true_iff.mp combine
  conv at recCall => lhs; whnf
  split at recCall <;> try contradiction
  conv at recCall => lhs; whnf
  split at recCall <;> try contradiction
  conv at add => lhs; whnf
  split at add <;> try contradiction
  unfold Addition at prior
  simp only [mean,means,meanBinary,word,if_true,zero,one,Option.getD_some,byte,math,
    Bool.false_eq_true,if_false,judgedYes,Image.numInt,prior,(given gp vs).1,(given gp vs).2]
  simp only [either,applyTotal]
  split <;> rfl

#print axioms first
#print axioms second
end Makoto.S1.Raw.Full.Goal.Ranked.Workspace
