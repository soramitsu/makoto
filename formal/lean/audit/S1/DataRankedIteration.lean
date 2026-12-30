import DataRankedVectorRead

/-! Combine a syntax-directed step on the third argument with
    a finite invariant for the previous result. All calls beyond
    the recursive one must be to earlier declarations. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Iteration
open Schema
open Countdown (Position Invariant)
open FiniteChain (Args)
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Code where
  initial : Spec
  bind : Nat
  step : Spec

def form (p : Program) (i : Nat) : Spec → Option Code
  | ⟨.If ⟨.Binary .Eq ⟨.Local 2,.MathInt,_⟩ ⟨.Int "0",_,_⟩,_,_⟩ init
      ⟨.Let b ⟨.Call j [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩,
        ⟨.Binary .Sub ⟨.Local 2,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],ty,_⟩ next,_,_⟩,_,_⟩ =>
    if i == j && !isBool p ty then some ⟨init,b.id,next⟩ else none
  | _ => none

def safe (i : Nat) (f : SpecFn) (c : Code) : Bool :=
  decide (f.params = [0,1,2]) && says (Prefix.fixed i) c.initial &&
    says (Prefix.fixed i) c.step

def read (p : Program) (i : Nat) (f : SpecFn) : Option Code :=
  (form p i f.body).filter (safe i f)

noncomputable def apply (p : Program) (f : SpecFn) (c : Code) (b : Meaning) (xs : Args) (y : Image) :=
  let v := View.given f xs
  either (arg xs 2 = .int 0) (@mean b p v c.initial) (@mean b p (v.bind c.bind y) c.step)

variable {p : Program} {M b : Meaning} {i : Nat} {f : SpecFn} {c : Code}

theorem equation (ok : read p i f = some c) (same : Same M b (Prefix.fixed i)) (xs : Args) :
    @mean M p (.given f xs) f.body =
      apply p f c b xs (@Meaning.value M i (Position.third.next xs)) := by
  obtain ⟨shape,valid⟩ := Option.filter_eq_some_iff.mp ok
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨params,base⟩,step⟩ := valid
  obtain ⟨x,y,z⟩ := FiniteChain.given3 params xs
  generalize f.body = raw at shape ⊢
  unfold form at shape
  split at shape <;> try contradiction
  split at shape <;> try contradiction
  rename_i hit
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hit
  obtain ⟨rfl,ty⟩ := hit
  cases shape
  simp only [mean,means,meanBinary,ty,FiniteChain.math,FiniteChain.one,FiniteChain.zero,
    Option.getD_some,judgedYes,Bool.false_eq_true,if_false,x,y,z,
    same.mean _ _ base,same.mean _ _ step,apply]
  rfl

structure Closed (p : Program) (f : SpecFn) (c : Code) (b : Meaning) where
  pool : Args → List Image
  seed : Args → Image
  start : ∀ xs, seed xs ∈ pool xs
  step : ∀ xs, (arg xs 2).num < 0 → ∀ y, y ∈ pool (Position.third.next xs) →
    @mean b p ((View.given f xs).bind c.bind y) c.step ∈ pool xs

noncomputable def Closed.rule (h : Closed p f c b) : Invariant where
  key := .third
  apply := apply p f c b
  pool := h.pool
  seed := h.seed
  start := h.start
  closed := by
    intro xs neg y member
    have ne : arg xs 2 ≠ .int 0 := by
      intro eq
      change (arg xs 2).num < 0 at neg
      simp [eq] at neg
    simp only [apply,either,if_neg ne]
    exact h.step _ neg _ member

def Works (p : Program) (i : Nat) (f : SpecFn) (b : Meaning) : Prop :=
  ∃ v : Args → Image, ∀ N : Meaning, Same N b (Prefix.fixed i) →
    @Meaning.value N i = v → ∀ xs, v xs = @mean N p (.given f xs) f.body

theorem works (ok : read p i f = some c) (h : Closed p f c b) :
    Works p i f b := by
  refine ⟨h.rule.result,?_⟩
  intro N same selected xs
  rw [equation ok same xs,selected]
  exact h.rule.solves xs

#print axioms equation
#print axioms works
end Makoto.S1.Raw.Full.Goal.Ranked.Iteration
