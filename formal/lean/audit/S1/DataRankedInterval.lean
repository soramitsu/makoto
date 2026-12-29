import DataRankedHelper

/-! A three- or four-argument recurrence tests equality of the
    last two arguments and decreases the last. The test may never
    succeed, even on a list of integers. Finite helper outputs suffice
    for existence at every offset. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Interval
open Schema
open FiniteChain (Args Link)
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Code where
  extra : Bool
  initial : Spec
  helper : Nat
  data : Spec

def Code.params (c : Code) : List Nat := if c.extra then [0,1,2,3] else [0,1,2]
def Code.key (c : Code) := if c.extra then 3 else 2

def Code.put (c : Code) (xs : Args) (i : Int) : Args :=
  if c.extra then [arg xs 0,arg xs 1,arg xs 2,.int i] else [arg xs 0,arg xs 1,.int i]

def form (i : Nat) : Spec → Option Code
  | ⟨.If ⟨.Binary .Eq ⟨.Local 2,.MathInt,_⟩ ⟨.Local 1,.MathInt,_⟩,.Bool,_⟩ z
      ⟨.Call k [⟨.Call j [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩,
        ⟨.Binary .Sub ⟨.Local 2,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],.Int .U64,_⟩,d],
        .Int .U64,_⟩,.Int .U64,_⟩ =>
    if i == j then some ⟨false,z,k,d⟩ else none
  | ⟨.If ⟨.Binary .Eq ⟨.Local 3,.MathInt,_⟩ ⟨.Local 2,.MathInt,_⟩,.Bool,_⟩ z
      ⟨.Call k [⟨.Call j [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩,⟨.Local 2,_,_⟩,
        ⟨.Binary .Sub ⟨.Local 3,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],.Int .U64,_⟩,d],
        .Int .U64,_⟩,.Int .U64,_⟩ =>
    if i == j then some ⟨true,z,k,d⟩ else none
  | _ => none

def safe (p : Program) (f : SpecFn) (c : Code) : Bool :=
  decide (f.params = c.params) && FiniteChain.closed c.initial &&
    FiniteChain.closed c.data && Helpers.parent p c.helper

def read (p : Program) (i : Nat) (f : SpecFn) : Option Code :=
  (form i f.body).filter (safe p f)

open Classical in
noncomputable def combine (p : Program) (f : SpecFn) (c : Code) (xs : Args) (y : Image) : Image :=
  if arg xs c.key = arg xs (c.key-1) then @mean FiniteChain.empty p (.given f xs) c.initial
  else @Meaning.value (Helpers.model p) c.helper [y,@mean FiniteChain.empty p (.given f xs) c.data]

variable {p : Program} {f : SpecFn} {i : Nat} {c : Code}

theorem bounded (ok : safe p f c = true) (xs : Args) :
    ∃ ys : List Image, ∀ y, combine p f c xs y ∈ ys := by
  refine ⟨@mean FiniteChain.empty p (.given f xs) c.initial ::
    (FiniteChain.words 64).map Helpers.inverted,?_⟩
  intro y
  unfold combine
  split
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (Helpers.bounded (Bool.and_eq_true_iff.mp ok).2 _)

noncomputable def link (p : Program) (f : SpecFn) (c : Code) (ok : safe p f c = true) : Link where
  index := fun xs => arg xs c.key
  put := c.put
  apply := combine p f c
  finite := bounded ok
  get := by
    intro xs j
    unfold Code.put Code.key
    split <;> rfl
  set := by
    intro xs k j
    unfold Code.put
    split <;> rfl

theorem parsed (ok : read p i f = some c) : safe p f c = true :=
  (Option.filter_eq_some_iff.mp ok).2

#print axioms bounded
#print axioms parsed
end Makoto.S1.Raw.Full.Goal.Ranked.Interval
