import OperandEntry

/-!
The outer condition is a property of a decoder, even if no operand
reads a conditional local. Inner selection and normal execution of
the producers are required only on the entered branch.
-/
namespace NiuePay.OperandSites
open OperandMachine OperandEntry OperandCorpus
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Site where
  gated : Bool
  index : Fin 4817

def Site.program (s : Site) : Program :=
  programs.get (s.index.cast size.symm)

def passed (s : Site) (r : Registers) := !s.gated || EntryCondition.holds r.flags

def test (s : Site) (r : Registers) (c : Bool) :=
  if s.gated then EntryCondition.testGate r.flags c else some true

theorem gate (s : Site) (r : Registers) (c : Bool) :
    test s r c = some (passed s r) := by
  cases h : s.gated <;> simp [test,passed,h,EntryCondition.checked]

structure Normal (r : Registers) (p : Program) : Prop where
  lhs : admissible (context sail false r) p
  available : backed sail r p
  vector : vectorReady r p lhs.choose
  arch : OperandPlan.Formula.scalar Scalar.Corpus.shape22 ∈ p.2 →
    (r.aarch32 || ExecutionHelpers.supports false r.features) = true

def atCall (s : Site) (r : Registers) := passed s r = true → Normal r s.program

def select (c : Bool) := if c then emitted else sail

theorem usable (c : Bool) (r : Registers) (p : Program) (ok : Normal r p) :
    admissible (context (select c) c r) p := by
  cases c with
  | false => exact ok.lhs
  | true =>
    change admissible (context emitted true r) p
    rw [context_eq sail emitted banks]
    exact ok.lhs

inductive Effect where
  | skip
  | invoke (args : List Scalar.Arg)

def evaluate (s : Site) (r : Registers) (ok : atCall s r) (c : Bool) : Option Effect :=
  if h : test s r c = some true then
    let n := ok (Option.some.inj ((gate s r c).symm.trans h))
    Effect.invoke <$> invoke (context (select c) c r) s.program (usable c r s.program n) c
  else if test s r c = some false then some .skip else none

theorem skipped (s : Site) (r : Registers) (no : passed s r = false) :
    ∃ ok : atCall s r, ∀ c, evaluate s r ok c = some .skip := by
  refine ⟨fun h => by simp [no] at h,fun c => ?_⟩
  unfold evaluate
  rw [dif_neg (by simp [gate,no])]
  simp [gate,no]

theorem reached (s : Site) (r : Registers) (ok : atCall s r) (yes : passed s r = true) :
    (∃ vs, vs.length = s.program.2.length ∧ ∀ c,
        evaluate s r ok c = some (.invoke vs)) ∧
    (∀ t, OperandPlan.Formula.writes t ∈ s.program.2 → stable r t) ∧
    (∀ p ∈ s.program.1, stable r p.t) ∧
    (OperandPlan.Formula.scalar Scalar.Corpus.shape22 ∈ s.program.2 →
      (r.aarch32 || ExecutionHelpers.supports false r.features) = true) := by
  have n := ok yes
  obtain ⟨⟨rhs,vs,len,src,dst⟩,traces,locals,_⟩ :=
    complete r s.program n.lhs n.available n.vector
  refine ⟨⟨vs,len,fun c => ?_⟩,traces,locals,n.arch⟩
  rw [evaluate,dif_pos (by simp [gate,yes])]
  cases c with
  | false => exact congrArg (Option.map Effect.invoke) src
  | true => exact congrArg (Option.map Effect.invoke) dst

theorem both (s : Site) (r : Registers) (ok : atCall s r) :
    ∃ result, ∀ c, evaluate s r ok c = some result := by
  cases h : passed s r with
  | false =>
    obtain ⟨_,q⟩ := skipped s r h
    exact ⟨.skip,q⟩
  | true =>
    obtain ⟨vs,_,q⟩ := (reached s r ok h).1
    exact ⟨.invoke vs,q⟩

#print axioms gate
#print axioms usable
#print axioms skipped
#print axioms reached
#print axioms both
end NiuePay.OperandSites
