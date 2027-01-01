import Makoto.V2

/-!
The window endpoints and the field path come from the requested claim.
A candidate length is usable only under positive conjunctions of
original hypotheses. The same path must provide both the claim's list
and the equality. -/
namespace NativeProof.FieldSlice
open Makoto.Seq Makoto.V2

structure Path where
  root : Nat
  first : String
  rest : List String
  deriving DecidableEq

structure Window where
  path : Path
  lo : Nat
  hi : Nat

structure Values where
  field : Path → List Int
  binder : Nat → Int

/-- Projection of a source hypothesis. Ignored syntax is never a source
of a bound. In particular implication, disjunction and quantified
bodies have no children in this projection. -/
inductive Hyp where
  | both (l r : Hyp)
  | length (path : Path) (literal : Int)
  | fixed (binder : Nat) (literal : Int)
  | bounded (binder : Nat)
  | ordered (lo hi : Nat)
  | capped (binder : Nat) (path : Path) (strict : Bool)
  | skip

def Hyp.holds (v : Values) : Hyp → Prop
  | .both a b => a.holds v ∧ b.holds v
  | .length p n => len (v.field p) = n
  | .fixed i n => v.binder i = n
  | .bounded i => 0 ≤ v.binder i ∧ v.binder i ≤ 18446744073709551615
  | .ordered i j => v.binder i ≤ v.binder j
  | .capped i p strict =>
    if strict then v.binder i < len (v.field p) else v.binder i ≤ len (v.field p)
  | .skip => True

def Holds (v : Values) : List Hyp → Prop
  | [] => True
  | h::hs => h.holds v ∧ Holds v hs

/-- The list acts as the remaining stack followed by the later outer
hypotheses. Traversal consumes one unit of fuel per visited node. -/
def seek (key : Path) : Nat → List Hyp → Option Int
  | 0, _ | _+1, [] => none
  | fuel+1, .both l r :: hs => seek key fuel (l::r::hs)
  | fuel+1, .length p n :: hs =>
    if p = key ∧ 0 ≤ n then some n else seek key fuel hs
  | fuel+1, _ :: hs => seek key fuel hs

theorem found {key : Path} {n : Int} {v : Values} {hs : List Hyp} {fuel : Nat}
    (ok : seek key fuel hs = some n) (holds : Holds v hs) :
    len (v.field key) = n ∧ 0 ≤ n := by
  induction fuel generalizing hs with
  | zero => cases ok
  | succ fuel ih =>
    cases hs with
    | nil => cases ok
    | cons h hs =>
      obtain ⟨first,tail⟩ := holds
      cases h with
      | both l r => exact ih ok ⟨first.1,first.2,tail⟩
      | length p m =>
        rw [seek] at ok
        split at ok
        · rename_i yes
          cases ok
          exact ⟨yes.1 ▸ first,yes.2⟩
        · exact ih ok tail
      | fixed | bounded | ordered | capped | skip => exact ih ok tail

/-- Lifted from the claim template of the rule by lowering.sh field_slice. -/
def production (lo hi n : Int) : Prop :=
  ((0 ≤ lo) ∧ ((lo < hi) ∧ (hi ≤ n)))

theorem width {α : Type} (xs : List α) (lo hi n : Int)
    (size : len xs = n) (bounds : production lo hi n) :
    len (list_slice xs lo hi) = hi - lo := by
  simp only [production,len,list_slice,List.length_take,List.length_drop] at *
  omega

theorem nonempty {α : Type} (xs : List α) (lo hi n : Int)
    (size : len xs = n) (bounds : production lo hi n) :
    len (list_slice xs lo hi) > 0 := by
  rw [width xs lo hi n size bounds]
  exact Int.sub_pos_of_lt bounds.2.1

def claim (w : Window) (v : Values) :=
  len (list_slice (v.field w.path) (v.binder w.lo) (v.binder w.hi)) > 0

theorem strengthen {hs : List Hyp} {fuel : Nat} {n : Int} (w : Window)
    (selected : seek w.path fuel hs = some n)
    (checked : ∀ v, Holds v hs → production (v.binder w.lo) (v.binder w.hi) n) :
    ∀ v, Holds v hs → claim w v := by
  intro v h
  exact nonempty _ _ _ _ (found selected h).1 (checked v h)

/-- Each of the three inequalities and matching the original field
length is necessary for this implication in general. -/
theorem controls :
    (∃ (xs : List Int) (lo hi : Int), lo < hi ∧ hi ≤ len xs ∧
      len (list_slice xs lo hi) = 0) ∧
    (∃ (xs : List Int) (lo hi : Int), 0 ≤ lo ∧ hi ≤ len xs ∧
      len (list_slice xs lo hi) = 0) ∧
    (∃ (xs : List Int) (lo hi : Int), 0 ≤ lo ∧ lo < hi ∧
      len (list_slice xs lo hi) = 0) ∧
    (∃ (xs ys : List Int) (lo hi : Int), production lo hi (len ys) ∧
      len (list_slice xs lo hi) = 0) :=
  ⟨⟨[], -1, 0, by decide⟩,⟨[6], 0, 0, by decide⟩,
   ⟨[6], 1, 2, by decide⟩,⟨[],[6], 0, 1, by unfold production; decide⟩⟩

end NativeProof.FieldSlice
