import DataRankedIntervalFill

/-! A forward-moving position is a decreasing integer after
    negation. The outer U64 OR bounds the range of the recursive
    branch, even on an unbounded path through the input. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Padded
open Schema
open Digits (arg)
open FiniteChain (Args Link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Code where
  test : Spec
  initial : Spec
  shift : Spec
  data : Spec

def form (i : Nat) : Spec → Option Code
  | ⟨.If t z ⟨.Machine .BitOr .U64
      [⟨.Machine .ShlWrap .U64 [⟨.Call j [⟨.Local 0,_,_⟩,
        ⟨.Binary .Add ⟨.Local 1,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩,
        ⟨.Local 2,_,_⟩],.Int .U64,_⟩,s],_,_⟩,d],_,_⟩,.Int .U64,_⟩ =>
    if i == j then some ⟨t,z,s,d⟩ else none
  | _ => none

def safe (f : SpecFn) (c : Code) : Bool :=
  decide (f.params = [0,1,2]) && FiniteChain.closed c.test && FiniteChain.closed c.initial &&
    FiniteChain.closed c.shift && FiniteChain.closed c.data

def read (i : Nat) (f : SpecFn) : Option Code := (form i f.body).filter (safe f)

def put (xs : Args) (i : Int) : Args := [arg xs 0,.int (-i),arg xs 2]

noncomputable def combine (p : Program) (f : SpecFn) (c : Code) (xs : Args) (y : Image) : Image :=
  let eval := @mean FiniteChain.empty p (.given f xs)
  either (eval c.test).yes (eval c.initial)
    (.int (wordMean .BitOr .U64 (wordMean .ShlWrap .U64 y.num (eval c.shift).num) (eval c.data).num))

noncomputable def link (p : Program) (f : SpecFn) (c : Code) : Link where
  index := fun xs => .int (-(arg xs 1).num)
  put := put
  apply := combine p f c
  finite := by
    intro xs
    refine ⟨@mean FiniteChain.empty p (.given f xs) c.initial :: FiniteChain.words 64,?_⟩
    intro y
    simp only [combine,either]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (FiniteChain.bitOr _ _)
  get := by
    intro xs i
    change Image.int (- -i) = _
    rw [Int.neg_neg]
  set := fun _ _ _ => rfl

variable {p : Program} {i : Nat} {f : SpecFn} {c : Code} {M : Meaning}

theorem equation (ok : read i f = some c) (xs : Args) :
    @mean M p (.given f xs) f.body = (link p f c).body (@Meaning.value M i) xs := by
  obtain ⟨code,valid⟩ := Option.filter_eq_some_iff.mp ok
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨params,test⟩,base⟩,dist⟩,data⟩ := valid
  obtain ⟨x,y,z⟩ := FiniteChain.given3 params xs
  have word : isBool p (.Int .U64) = false := rfl
  generalize f.body = raw at code ⊢
  unfold form at code
  split at code <;> try contradiction
  split at code <;> try contradiction
  rename_i equal
  rw [beq_iff_eq] at equal
  subst i
  cases code
  simp only [mean,means,meanBinary,FiniteChain.one,word,Option.getD_some,x,y,z,
    Bool.false_eq_true,if_false,FiniteChain.stable test M p,FiniteChain.stable base M p,
    FiniteChain.stable dist M p,FiniteChain.stable data M p]
  simp only [Link.body,link,combine,put,Image.numInt]
  rw [show -(-(arg xs 1).num-1) = (arg xs 1).num+1 by omega]
  rfl

#print axioms equation
end Makoto.S1.Raw.Full.Goal.Ranked.Padded
