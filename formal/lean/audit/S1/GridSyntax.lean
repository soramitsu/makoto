import ForestSyntax

/-! Two independent countdown variables. A byte read selects the
call before each allocation attempt. Endpoints need not share a base. -/
namespace Makoto.S1.Grid

structure Index where
  inner : Bool
  offset : Nat
  deriving DecidableEq

def Index.base (e : Index) (n k : Nat) := if e.inner then k else n
def Index.atPoint (e : Index) (n k : Nat) := e.base n k + e.offset

structure Arg where
  root : Nat
  lo : Index
  hi : Index
  deriving DecidableEq

structure Call where
  a : Arg
  b : Arg
  c : Arg
  deriving DecidableEq

def Arg.atPoint (a : Arg) (n k : Nat) : Forest.Arg :=
  ⟨a.root, a.lo.atPoint n k, a.hi.atPoint n k⟩

def Call.atPoint (g : Call) (n k : Nat) : Forest.Call :=
  ⟨g.a.atPoint n k, g.b.atPoint n k, g.c.atPoint n k⟩

structure Shape where
  sizes : List Nat
  l : Nat
  m : Nat
  v : Nat
  w : Nat
  root : Nat
  index : Index
  threshold : Nat
  yes : Call
  no : Call
  posts : List (Nat × Nat)
  deriving DecidableEq

def Arg.Bounded (a : Arg) (r : Nat) :=
  a.root < r ∧ a.lo.offset < 2^64 ∧ a.hi.offset < 2^64

def Call.Bounded (g : Call) (r : Nat) :=
  g.a.Bounded r ∧ g.b.Bounded r ∧ g.c.Bounded r ∧
  g.a.root ≠ g.b.root ∧ g.a.root ≠ g.c.root ∧ g.b.root ≠ g.c.root

def Shape.Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧ q.v < 2^64 ∧ q.w < 2^64 ∧
  q.root < q.sizes.length ∧ q.index.offset < 2^64 ∧ q.threshold < 256 ∧
  q.yes.Bounded q.sizes.length ∧ q.no.Bounded q.sizes.length ∧
  ∀ p ∈ q.posts, p.1 < q.sizes.length

def Arg.Fits (a : Arg) (ns : List Nat) (n k : Nat) :=
  a.lo.atPoint n k < a.hi.atPoint n k ∧ a.hi.atPoint n k ≤ Forest.size ns a.root

def Call.Fits (g : Call) (ns : List Nat) (n k : Nat) :=
  g.a.Fits ns n k ∧ g.b.Fits ns n k ∧ g.c.Fits ns n k

def Shape.Fits (q : Shape) (n k : Nat) :=
  q.index.atPoint n k < Forest.size q.sizes q.root ∧
  (0 < q.threshold → q.yes.Fits q.sizes n k) ∧ q.no.Fits q.sizes n k

def Shape.Safe (q : Shape) :=
  q.l ≤ q.v ∧ (0 < q.v → q.m ≤ q.w) ∧ ∀ n < q.v, ∀ k < q.w, q.Fits n k

def Shape.PostsOK (q : Shape) :=
  ∀ p ∈ q.posts, Forest.size q.sizes p.1 = p.2

theorem Shape.post_roots {q : Shape} (h : q.Bounded) :
    ∀ p ∈ q.posts, p.1 < q.sizes.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,posts⟩ := h
  exact posts

instance (a : Arg) (n : Nat) : Decidable (a.Bounded n) := by unfold Arg.Bounded; infer_instance
instance (g : Call) (n : Nat) : Decidable (g.Bounded n) := by unfold Call.Bounded; infer_instance
instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (a : Arg) (ns : List Nat) (n k : Nat) : Decidable (a.Fits ns n k) := by
  unfold Arg.Fits; infer_instance
instance (g : Call) (ns : List Nat) (n k : Nat) : Decidable (g.Fits ns n k) := by
  unfold Call.Fits; infer_instance
instance (q : Shape) (n k : Nat) : Decidable (q.Fits n k) := by unfold Shape.Fits; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance
instance (q : Shape) : Decidable q.PostsOK := by unfold Shape.PostsOK; infer_instance

end Makoto.S1.Grid
