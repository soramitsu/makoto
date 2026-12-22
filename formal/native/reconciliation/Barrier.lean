import Std

/-!
Sail DMB and DSB procedures in the emulator configuration. A request retains
all continuations, including distinct responses to consecutive EL and HCR
reads. The transaction-failure handler may either return or raise. The
environment supplies its own state updates at each request.
-/
namespace NiuePay.Barrier
set_option autoImplicit false

inductive Domain where
  | OuterShareable | Nonshareable | InnerShareable | FullSystem
  deriving DecidableEq, BEq

inductive Access where
  | Reads | Writes | All
  deriving DecidableEq

inductive Alias where
  | SSBB | PSSBB | DSB
  deriving DecidableEq, BEq

inductive Kind where
  | dmb | dsb
  deriving DecidableEq

inductive Test where
  | condition | featXS | using32AtEL2 | hcrxEnabled | fnXS | el2Enabled
  | tme | depthPositive | failureRaises
  deriving DecidableEq

inductive Field where
  | el | bsu
  deriving DecidableEq

inductive Tree where
  | done | assertion | undefinedInstruction | propagate | impossible
  | two (q : Test) (no yes : Tree)
  | four (q : Field) (zero one two three : Tree)
  | send (kind : Kind) (domain : Domain) (access : Access) (xs : Bool) (next : Tree)

def test (q : Test) (k : Bool → Tree) := Tree.two q (k false) (k true)
def field (q : Field) (k : Nat → Tree) := Tree.four q (k 0) (k 1) (k 2) (k 3)

-- Observable answers are causal. Even an early environmental stop matters.
inductive Reply (σ : Type) where
  | stop (state : σ)
  | answer (state : σ) (value : Bool)

structure Oracle (σ : Type) where
  query : Test → σ → Reply σ
  readField : Field → σ → σ × Fin 4
  barrier : Kind → Domain → Access → Bool → σ → σ

inductive Exit where
  | returned | failed | undefinedInstruction | propagated | stopped | impossible

def run {σ : Type} (o : Oracle σ) : Tree → σ → Exit × σ
  | .impossible, s => (.impossible, s)
  | .done, s => (.returned, s)
  | .assertion, s => (.failed, s)
  | .undefinedInstruction, s => (.undefinedInstruction, s)
  | .propagate, s => (.propagated, s)
  | .two q a b, s =>
    match o.query q s with
    | .stop t => (.stopped, t)
    | .answer t false => run o a t
    | .answer t true => run o b t
  | .four q a b c d, s =>
    match o.readField q s with
    | (t, 0) => run o a t
    | (t, 1) => run o b t
    | (t, 2) => run o c t
    | (t, _) => run o d t
  | .send kind dom acc xs next, s => run o next (o.barrier kind dom acc xs s)

theorem run_related {σ τ : Type} (f : Oracle σ) (g : Oracle τ) (R : σ → τ → Prop)
    (queries : ∀ q s t, R s t →
      match f.query q s, g.query q t with
      | .stop a, .stop b => R a b
      | .answer a x, .answer b y => R a b ∧ x = y
      | _, _ => False)
    (fields : ∀ q s t, R s t → R (f.readField q s).1 (g.readField q t).1 ∧
      (f.readField q s).2 = (g.readField q t).2)
    (sends : ∀ k d a x s t, R s t → R (f.barrier k d a x s) (g.barrier k d a x t))
    (u v : Tree) (e : u = v) (s : σ) (t : τ) (h : R s t) :
    (run f u s).1 = (run g v t).1 ∧ R (run f u s).2 (run g v t).2 := by
  subst v
  induction u generalizing s t with
  | two q a b ia ib =>
    have step := queries q s t h
    cases hf : f.query q s <;> cases hg : g.query q t <;>
      simp [run, hf, hg] at step ⊢
    · exact step
    · rcases step with ⟨hr, rfl⟩
      rename_i _ flag _
      cases flag
      · exact ia _ _ hr
      · exact ib _ _ hr
  | four q a b c d ia ib ic id =>
    have step := fields q s t h
    cases hf : f.readField q s with
    | mk m i =>
      cases hg : g.readField q t with
      | mk n j =>
        simp [hf,hg] at step
        rcases step with ⟨hr, rfl⟩
        simp only [run,hf,hg]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi with h₁ | h₁ | h₁ | h₁ <;> subst i
        · exact ia _ _ hr
        · exact ib _ _ hr
        · exact ic _ _ hr
        · exact id _ _ hr
  | send k d a x _ ih => exact ih _ _ (sends k d a x s t h)
  | _ => exact ⟨rfl, h⟩

theorem bsu (x : Nat) : 3 &&& (x >>> 10) = x / 1024 % 4 := by
  rw [Nat.and_comm, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod (x / 1024) 2

theorem fnXS (x : Nat) : 1 &&& (x >>> 3) = x / 8 % 2 := by
  rw [Nat.and_comm, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod (x / 8) 1

namespace Sail

def low (yes no : Tree) : Tree :=
  field .el fun a => if a == 0 then yes else field .el fun b => if b == 1 then yes else no

def xs (thumbOrArm : Bool) (k : Bool → Tree) : Tree :=
  let off := k false
  let enabled := Tree.two .hcrxEnabled off (test .fnXS k)
  .two .featXS off (low (if thumbOrArm then .two .using32AtEL2 enabled off else enabled) off)

def upgrade (d : Domain) (k : Domain → Tree) : Tree :=
  let action := field .bsu fun a =>
    let d := if a == 3 then Domain.FullSystem else d
    field .bsu fun b =>
      let d := if b == 2 && d != .FullSystem then Domain.OuterShareable else d
      field .bsu fun c => k (if c == 1 && d == .Nonshareable then .InnerShareable else d)
  low (.two .el2Enabled (k d) action) (k d)

def domain (i : Nat) : Domain :=
  match i with
  | 0 => .OuterShareable
  | 1 => .Nonshareable
  | 2 => .InnerShareable
  | _ => .FullSystem

def parts (i : Nat) : Domain × Access :=
  match i % 4 with
  | 0 => (.FullSystem, .All)
  | 1 => (domain (i / 4), .Reads)
  | 2 => (domain (i / 4), .Writes)
  | _ => (domain (i / 4), .All)

def arm (k : Kind) (i : Nat) : Tree :=
  let send := fun x => upgrade (parts i).1 fun d => .send k d (parts i).2 x .done
  .two .condition .done (match k with
    | .dmb => send false
    | .dsb => xs true fun x =>
      if i / 8 == 0 && i % 4 == 0 then .assertion else send x)

def doDSB (d : Domain) (a : Access) (nxs : Bool) : Tree :=
  let issue := fun x => Tree.send .dsb d a x .done
  let next := if nxs then issue true else xs false issue
  .two .tme next (.two .depthPositive next (.two .failureRaises next .propagate))

def a64 (k : Kind) (i : Nat) : Tree :=
  let (d, a) := parts i
  match k with
  | .dmb => .send .dmb d a false .done
  | .dsb => if i == 0 || i == 4 then .done else doDSB d a false

def nxs (i : Nat) : Tree :=
  .two .featXS .undefinedInstruction (doDSB (domain i) .All true)

end Sail

#print axioms run_related
#print axioms bsu
#print axioms fnXS
end NiuePay.Barrier
