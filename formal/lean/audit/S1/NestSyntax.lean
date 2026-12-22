import GridDecodePlans

/-! A finite stack of independent countdowns. After each subtraction,
the accumulated index includes that level's counter. The two bases for
Grid indices are the final counter (false) and accumulated sum (true). -/
namespace Makoto.S1.Nest

structure Layer where
  second : Bool
  cap : Nat
  deriving DecidableEq

def Layer.seed (d : Layer) (i j : Nat) := if d.second then j else i

structure Load where
  root : Nat
  index : Grid.Index
  deriving DecidableEq

structure Extra where
  either : Bool
  left : Load
  right : Load
  gt : Bool
  deriving DecidableEq

structure Shape where
  sizes : List Nat
  l : Nat
  m : Nat
  layers : List Layer
  left : Load
  right : Load
  gt : Bool
  yes : Grid.Call
  no : Grid.Call
  posts : List (Nat × Nat)
  extra : Option Extra := none
  deriving DecidableEq

def Shape.extraSlots (q : Shape) := if q.extra.isSome then 8 else 0
def Shape.extraSites (q : Shape) := if q.extra.isSome then 10 else 0
def Shape.extraBinders (q : Shape) := if q.extra.isSome then 10 else 0
def Extra.rhsOffset (e : Extra) := if e.either then 9 else 8

def Load.Bounded (a : Load) (r : Nat) := a.root < r ∧ a.index.offset < 2^64

def Shape.ExtraOK (q : Shape) :=
  match q.extra with
  | none => True
  | some e => e.left.Bounded q.sizes.length ∧ e.right.Bounded q.sizes.length ∧
    e.left.root ≠ e.right.root ∧ e.left.root ≠ q.left.root ∧ e.left.root ≠ q.right.root ∧
    e.right.root ≠ q.left.root ∧ e.right.root ≠ q.right.root

def Shape.Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧
  q.layers ≠ [] ∧ (∀ d ∈ q.layers, d.cap < 2^64) ∧
  q.left.Bounded q.sizes.length ∧ q.right.Bounded q.sizes.length ∧ q.left.root ≠ q.right.root ∧
  q.yes.Bounded q.sizes.length ∧ q.no.Bounded q.sizes.length ∧
  (∀ p ∈ q.posts, p.1 < q.sizes.length) ∧ q.ExtraOK

def Load.Fits (a : Load) (ns : List Nat) (last sum : Nat) :=
  a.index.atPoint last sum < Forest.size ns a.root

def Shape.ExtraFits (q : Shape) (last sum : Nat) :=
  match q.extra with
  | none => True
  | some e => e.left.Fits q.sizes last sum ∧ e.right.Fits q.sizes last sum

def Shape.Fits (q : Shape) (last sum : Nat) :=
  q.left.Fits q.sizes last sum ∧ q.right.Fits q.sizes last sum ∧
  q.yes.Fits q.sizes last sum ∧ q.no.Fits q.sizes last sum ∧ q.ExtraFits last sum

def Shape.Accept (q : Shape) (sum last : Nat) : List Layer → Prop
  | [] => q.Fits last sum
  | d::ds => d.seed q.l q.m ≤ d.cap ∧ ∀ n < d.cap,
    sum+n < 2^64 ∧ q.Accept (sum+n) n ds

def Shape.Safe (q : Shape) := q.Accept 0 0 q.layers

def Shape.PostsOK (q : Shape) := ∀ p ∈ q.posts, Forest.size q.sizes p.1 = p.2

def Shape.cuts (q : Shape) :=
  (List.range q.sizes.length).filter fun i => q.yes.writes i || q.no.writes i

theorem Shape.mem_cuts {q : Shape} {i : Nat} :
    i ∈ q.cuts ↔ i < q.sizes.length ∧ (q.yes.writes i || q.no.writes i) = true := by
  simp [cuts]

theorem Shape.cuts_nodup (q : Shape) : q.cuts.Nodup := List.nodup_range.filter _

theorem Shape.post_roots {q : Shape} (h : q.Bounded) :
    ∀ p ∈ q.posts, p.1 < q.sizes.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,posts⟩ := h
  exact posts.1

instance (a : Load) (r : Nat) : Decidable (a.Bounded r) := by unfold Load.Bounded; infer_instance
instance (q : Shape) : Decidable q.ExtraOK := by unfold Shape.ExtraOK; split <;> infer_instance
instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (a : Load) (ns : List Nat) (i j : Nat) : Decidable (a.Fits ns i j) := by
  unfold Load.Fits; infer_instance
instance (q : Shape) (n k : Nat) : Decidable (q.ExtraFits n k) := by
  unfold Shape.ExtraFits; split <;> infer_instance
instance (q : Shape) (n k : Nat) : Decidable (q.Fits n k) := by unfold Shape.Fits; infer_instance
instance (q : Shape) : Decidable q.PostsOK := by unfold Shape.PostsOK; infer_instance

end Makoto.S1.Nest
