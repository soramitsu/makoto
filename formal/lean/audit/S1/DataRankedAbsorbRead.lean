import DataRankedAbsorb

/-! The actual parameter list determines which recursive argument
    must be the predecessor. Any other argument can depend on the
    current state but cannot rely on an unsolved function call. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Absorb
open Schema
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Mode where
  | times | both

def Mode.fixed : Mode → Image
  | .times => .int 0
  | .both => .bool false

noncomputable def Mode.apply (a y : Image) : Mode → Image
  | .times => .int (a.num * y.num)
  | .both => judged (a.yes ∧ y.yes)

theorem preserves (a : Image) (m : Mode) : Mode.apply a m.fixed m = m.fixed := by
  cases m
  · simp [Mode.apply,Mode.fixed]
  · simp [Mode.apply,Mode.fixed,judged,Image.yes,Image.bool]

structure Code where
  mode : Mode
  key : Nat
  initial : Spec
  factor : Spec
  args : List Spec

def predecessor (key : Nat) : Spec → Bool
  | ⟨.Binary .Sub ⟨.Local i,.MathInt,_⟩ ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩ => key == i
  | _ => false

def safe (f : SpecFn) (c : Code) : Bool :=
  FiniteChain.closed c.initial && FiniteChain.closed c.factor && saysAll (fun _ => false) c.args &&
    ((f.params.zip c.args).lookup c.key).any (predecessor c.key)

def form (i : Nat) : Spec → Option Code
  | ⟨.If ⟨.Binary .Eq ⟨.Local k,.MathInt,_⟩ ⟨.Int "0",_,_⟩,.Bool,_⟩ z
      ⟨.Binary .Mul a ⟨.Call j xs,.MathInt,_⟩,.MathInt,_⟩,.MathInt,_⟩ =>
    if i == j then some ⟨.times,k,z,a,xs⟩ else none
  | ⟨.If ⟨.Binary .Eq ⟨.Local k,.MathInt,_⟩ ⟨.Int "0",_,_⟩,.Bool,_⟩ z
      ⟨.Binary .And a ⟨.Call j xs,.Bool,_⟩,.Bool,_⟩,.Bool,_⟩ =>
    if i == j then some ⟨.both,k,z,a,xs⟩ else none
  | _ => none

def read (i : Nat) (f : SpecFn) : Option Code := (form i f.body).filter (safe f)

variable {p : Program} {i : Nat} {f : SpecFn} {c : Code}

theorem advances (ok : safe f c = true) (p : Program) (xs : Args) :
    (View.given f (@means FiniteChain.empty p (.given f xs) c.args)).cur c.key =
      .int (((View.given f xs).cur c.key).num-1) := by
  obtain ⟨e,hit,pred⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  have same := lookup (p := p) (M := FiniteChain.empty) (v := .given f xs) f.params hit
  unfold predecessor at pred
  split at pred <;> try contradiction
  rw [← eq_of_beq pred] at same
  simp only [View.given] at same ⊢
  rw [same]
  simp only [mean,FiniteChain.one,Option.getD_some]
  rfl

noncomputable def rule (p : Program) (f : SpecFn) (c : Code) (ok : safe f c = true) : Rule where
  index := fun xs => (View.given f xs).cur c.key
  next := fun xs => @means FiniteChain.empty p (.given f xs) c.args
  initial := fun xs => @mean FiniteChain.empty p (.given f xs) c.initial
  combine := fun xs y => Mode.apply (@mean FiniteChain.empty p (.given f xs) c.factor) y c.mode
  fixed := c.mode.fixed
  predecessor := advances ok p
  preserves := fun _ => preserves _ _

theorem parsed (hit : read i f = some c) : safe f c = true :=
  (Option.filter_eq_some_iff.mp hit).2

#print axioms preserves
#print axioms advances
#print axioms parsed
end Makoto.S1.Raw.Full.Goal.Ranked.Absorb
