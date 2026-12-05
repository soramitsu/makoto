import audit.NativeProof.RadixDeclaration

namespace NativeProof.RadixRange
open Makoto.Seq
open NativeProof.RadixSyntax (Env)

inductive K | int | data | prop
abbrev K.typ : K → Type | .int => Int | .data => List Int | .prop => Prop

/-- Expressions accepted by Ukehi's range_check. The optional proof witness
is scoped only over the conditional's arms. The normalized result has no let
or dependent conditional. Unsupported expressions have no matching trace. -/
inductive R : K → Type where
  | iv (x : Nat) : R .int | seq (x : Nat) : R .data | lit (n : Int) : R .int
  | len (s : R .data) : R .int | ff : R .prop
  | le (a b : R .int) : R .prop | lt (a b : R .int) : R .prop
  | both (p q : R .prop) : R .prop
  | bindI (id : Nat) (v : R .int) (body : R k) : R k
  | when_ (witness : Option Nat) (p body : R .prop) : R .prop

def set (ρ : Env) (x : Nat) (v : Int) : Env :=
  {ρ with ints := fun i => if i=x then v else ρ.ints i}

def scope (ρ : Env) (x : Option Nat) (v : Int) : Env :=
  match x with | none => ρ | some id => set ρ id v

noncomputable def ev (ρ : Env) (proofValue : Int) : {k : K} → R k → k.typ
  | _,.iv x => ρ.ints x | _,.seq x => ρ.seqs x | _,.lit n => n
  | _,.len s => len (ev ρ proofValue s) | _,.ff => False
  | _,.le a b => ev ρ proofValue a ≤ ev ρ proofValue b
  | _,.lt a b => ev ρ proofValue a < ev ρ proofValue b
  | _,.both p q => ev ρ proofValue p ∧ ev ρ proofValue q
  | _,.bindI id v body => ev (set ρ id (ev ρ proofValue v)) proofValue body
  | _,.when_ id p body => @ite _ (ev ρ proofValue p) (Classical.propDecidable _)
      (ev (scope ρ id proofValue) proofValue body) False

abbrev Aliases := List (Nat × R .int)
def lookup (x : Nat) : Aliases → Option (R .int)
  | [] => none
  | (i,v)::xs => if x=i then some v else lookup x xs

/-- Every accepted occurrence of a value binder is either one of the
declared parameters or the nearest stored and previously normalized alias. -/
inductive Trace (params : List Nat) : Aliases → {k : K} → R k → R k → Prop where
  | var (p : x ∈ params) (unbound : lookup x env = none) : Trace params env (.iv x) (.iv x)
  | alias_ (known : lookup x env = some v) : Trace params env (.iv x) v
  | seq (p : x ∈ params) : Trace params env (.seq x) (.seq x)
  | lit (n : Int) : Trace params env (.lit n) (.lit n)
  | ff : Trace params env .ff .ff
  | len (h : Trace params env x y) : Trace params env (.len x) (.len y)
  | le (l : Trace params env a c) (r : Trace params env b d) : Trace params env (.le a b) (.le c d)
  | lt (l : Trace params env a c) (r : Trace params env b d) : Trace params env (.lt a b) (.lt c d)
  | both (l : Trace params env a c) (r : Trace params env b d) : Trace params env (.both a b) (.both c d)
  | bindI (fresh : x ∉ params) (free : lookup x env = none) (val_ : Trace params env v v')
      (body : Trace params ((x,v')::env) a b) : Trace params env (.bindI x v a) b
  | cond (fresh : ∀ x ∈ witness, x ∉ params ∧ lookup x env = none)
      (c : Trace params env p p') (body : Trace params env a a') :
      Trace params env (.when_ witness p a) (.both p' a')

def Represents (params : List Nat) (env : Aliases) (root here : Env) (proofValue : Int) :=
  (∀ x ∈ params, root.ints x = here.ints x ∧ root.seqs x = here.seqs x) ∧
    ∀ x v, lookup x env = some v → ev root proofValue v = here.ints x

private theorem fresh_set (params : List Nat) (env : Aliases) (root here : Env) (p x : Int)
    (i : Nat) (fresh : i ∉ params) (free : lookup i env = none)
    (rep : Represents params env root here p) : Represents params env root (set here i x) p := by
  refine ⟨fun j mem => ?_,fun j v h => ?_⟩
  · have ne : j ≠ i := fun eq => fresh (eq ▸ mem)
    simpa [set,ne] using rep.1 j mem
  · have ne : j ≠ i := by rintro rfl; simp [free] at h
    simpa [set,ne] using rep.2 j v h

theorem normalized (params : List Nat) (aliases : Aliases) {k : K} (t out : R k)
    (trace : Trace params aliases t out) (root here : Env) (p : Int)
    (fit : Represents params aliases root here p) : ev here p t = ev root p out := by
  induction trace generalizing here with
  | var mem _ => exact (fit.1 _ mem).1.symm
  | alias_ seen => exact (fit.2 _ _ seen).symm
  | seq mem => exact (fit.1 _ mem).2.symm
  | lit | ff => rfl
  | len _ ih => exact congrArg len (ih _ fit)
  | le _ _ il ir => simp only [ev,il _ fit,ir _ fit]
  | lt _ _ il ir => simp only [ev,il _ fit,ir _ fit]
  | both _ _ il ir => simp only [ev,il _ fit,ir _ fit]
  | @bindI id env v v' _ a b fresh free _ _ iv ib =>
    apply ib
    have old := fresh_set params env root here p (ev here p v) id fresh free fit
    refine ⟨old.1,fun j value lookupEq => ?_⟩
    by_cases match_ : j=id
    · subst j; simp [lookup] at lookupEq; subst value; simp [set,iv _ fit]
    · simp [lookup,match_] at lookupEq
      exact old.2 j value lookupEq
  | @cond witness env _ _ _ _ fresh c body ic ib =>
    have same : Represents params env root (scope here witness p) p := by
      cases witness with
      | none => exact fit
      | some id =>
        have h := fresh id (by simp)
        exact fresh_set params env root here p p id h.1 h.2 fit
    simp only [ev,ic _ fit,ib _ same]
    classical
    split <;> simp_all

def legal (s at_ : Nat) : R .prop :=
  .both (.le (.lit 0) (.iv at_)) (.lt (.iv at_) (.len (.seq s)))

theorem bounds_iff (s at_ v : Nat) (t : R .prop)
    (trace : Trace [s,at_,v] [] t (legal s at_)) (ρ : Env) (p : Int) :
    ev ρ p t ↔ 0 ≤ ρ.ints at_ ∧ ρ.ints at_ < len (ρ.seqs s) := by
  have equal := normalized _ [] _ _ trace ρ ρ p
    ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ h => by cases h⟩
  exact equal.to_iff

end NativeProof.RadixRange
