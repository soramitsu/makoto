import NestRunSchedule

/-! Affine increments over a stack of countdowns and short-circuit
trees over the current arrays. A second observation of the same cell
always has the same value in a single guard evaluation. -/
namespace Makoto.S1.Weighted
open Forest (Roots size Bytes)

structure Layer where
  second : Bool
  cap : Nat
  weight : Nat
  bias : Nat
  deriving DecidableEq

def Layer.seed (d : Layer) (i j : Nat) := if d.second then j else i
def Layer.next (d : Layer) (u n : Nat) := u + d.bias + n * d.weight
def Layer.Bounded (d : Layer) := d.cap < 2^64 ∧ d.weight < 2^64 ∧ d.bias < 2^64

inductive Cmp where
  | lt | gt | le | ge | eq | ne
  deriving DecidableEq

def Cmp.test (op : Cmp) (x y : Int) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .gt => decide (x > y)
  | .le => decide (x ≤ y)
  | .ge => decide (x ≥ y)
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)

def Cmp.value (op : Cmp) (l r : Nest.Load) (k u : Nat) (a : Roots) :=
  op.test (l.value k u a) (r.value k u a)

inductive Guard where
  | cmp (left right : Nest.Load) (op : Cmp)
  | neg (a : Guard)
  | join (either : Bool) (a b : Guard)
  deriving DecidableEq

namespace Guard

def slots : Guard → Nat
  | .cmp .. => 7
  | .neg a => a.slots + 1
  | .join _ a b => a.slots + 1 + b.slots

def sites : Guard → Nat
  | .cmp .. => 7
  | .neg a => a.sites + 1
  | .join _ a b => a.sites + 3 + b.sites

def binders : Guard → Nat
  | .cmp .. => 7
  | .neg a => a.binders + 1
  | .join _ a b => a.binders + b.binders + 3

def result : Guard → Nat
  | .cmp .. => 6
  | .neg a | .join _ a _ => a.slots

def Bounded : Guard → Nat → Prop
  | .cmp l r _, n => l.Bounded n ∧ r.Bounded n
  | .neg a, n => a.Bounded n
  | .join _ a b, n => a.Bounded n ∧ b.Bounded n

instance instDecidableBounded : (g : Guard) → (n : Nat) → Decidable (g.Bounded n)
  | .cmp _ _ _,_ => by rw [Bounded]; infer_instance
  | .neg a,n => by rw [Bounded]; exact instDecidableBounded a n
  | .join _ a b,n => by
    rw [Bounded]
    exact @instDecidableAnd _ _ (instDecidableBounded a n) (instDecidableBounded b n)

def eval : Guard → Nat → Nat → Roots → Bool
  | .cmp l r op, k, u, a => op.value l r k u a
  | .neg p, k, u, a => !(p.eval k u a)
  | .join either p q, k, u, a =>
    if p.eval k u a = either then either else q.eval k u a

def Safe : Guard → List Nat → Nat → Nat → Roots → Prop
  | .cmp l r _, ns, k, u, _ => l.Fits ns k u ∧ r.Fits ns k u
  | .neg p, ns, k, u, a => p.Safe ns k u a
  | .join either p q, ns, k, u, a =>
    p.Safe ns k u a ∧ (p.eval k u a ≠ either → q.Safe ns k u a)

end Guard

structure Shape where
  sizes : List Nat
  l : Nat
  m : Nat
  layers : List Layer
  guard : Guard
  yes : Grid.Call
  no : Grid.Call
  posts : List (Nat × Nat)
  deriving DecidableEq

namespace Shape

def Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧
  q.layers ≠ [] ∧ (∀ d ∈ q.layers, d.Bounded) ∧ q.guard.Bounded q.sizes.length ∧
  q.yes.Bounded q.sizes.length ∧ q.no.Bounded q.sizes.length ∧
  (∀ p ∈ q.posts, p.1 < q.sizes.length)

def takeYes (q : Shape) (k u : Nat) (a : Roots) := q.guard.eval k u a
def pick (q : Shape) (k u : Nat) (a : Roots) := if q.takeYes k u a then q.yes else q.no

def Fits (q : Shape) (k u : Nat) :=
  ∀ a : Roots, (∀ r, r < q.sizes.length → (a r).length = size q.sizes r) →
    (∀ r, r < q.sizes.length → Bytes (a r)) →
    q.guard.Safe q.sizes k u a ∧ (q.pick k u a).Fits q.sizes k u

def Accept (q : Shape) (u k : Nat) : List Layer → Prop
  | [] => q.Fits k u
  | d::ds => d.seed q.l q.m ≤ d.cap ∧ ∀ n < d.cap,
    d.next u n < 2^64 ∧ q.Accept (d.next u n) n ds

def Safe (q : Shape) := q.Accept 0 0 q.layers
def PostsOK (q : Shape) := ∀ p ∈ q.posts, size q.sizes p.1 = p.2

def cuts (q : Shape) :=
  (List.range q.sizes.length).filter fun i => q.yes.writes i || q.no.writes i

theorem mem_cuts {q : Shape} {i : Nat} :
    i ∈ q.cuts ↔ i < q.sizes.length ∧ (q.yes.writes i || q.no.writes i) = true := by
  simp [cuts]

theorem cuts_nodup (q : Shape) : q.cuts.Nodup := List.nodup_range.filter _

theorem post_roots {q : Shape} (h : q.Bounded) :
    ∀ p ∈ q.posts, p.1 < q.sizes.length := h.2.2.2.2.2.2.2.2

instance (d : Layer) : Decidable d.Bounded := by unfold Layer.Bounded; infer_instance
instance (q : Shape) : Decidable q.Bounded := by unfold Bounded; infer_instance
instance (q : Shape) : Decidable q.PostsOK := by unfold PostsOK; infer_instance

end Shape
end Makoto.S1.Weighted
