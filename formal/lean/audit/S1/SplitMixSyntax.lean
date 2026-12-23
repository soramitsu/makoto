import SignedSliceSyntax
import ForestDecodePlans

/-! Independent lower and upper inputs on each of the three loans.
Two countdowns supply a changing common base. Both counters have been
decremented at the point of use. -/
namespace Makoto.S1.SplitMix
open SignedSlice (Bounds)

structure Shape where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  u : Nat
  v : Nat
  a : Bounds
  b : Bounds
  d : Bounds
  e : Bounds
  f : Bounds
  g : Bounds

def Shape.sizes (q : Shape) := [q.n0,q.n1,q.n2]

def Shape.Bounded (q : Shape) :=
  q.n0 ≤ 65535 ∧ q.n1 ≤ 65535 ∧ q.n2 ≤ 65535 ∧ q.u < 2^64 ∧ q.v < 2^64 ∧
  q.a.Ordered ∧ q.b.Ordered ∧ q.d.Ordered ∧ q.e.Ordered ∧ q.f.Ordered ∧ q.g.Ordered

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded Bounds.Ordered; infer_instance

structure Values where
  a : Int
  b : Int
  d : Int
  e : Int
  f : Int
  g : Int

def Shape.Input (q : Shape) (p : Values) :=
  q.a.Has p.a ∧ q.b.Has p.b ∧ q.d.Has p.d ∧ q.e.Has p.e ∧ q.f.Has p.f ∧ q.g.Has p.g

def Values.call (p : Values) : Forest.Call :=
  ⟨⟨0,p.a.toNat,p.b.toNat⟩,⟨1,p.d.toNat,p.e.toNat⟩,⟨2,p.f.toNat,p.g.toNat⟩⟩

def pair (n k : Nat) (lo hi : Bounds) :=
  lo.hi < hi.lo ∧ (k : Int) + hi.hi ≤ n

def Shape.Safe (q : Shape) :=
  0 ≤ q.a.lo ∧ 0 ≤ q.b.lo ∧ 0 ≤ q.d.lo ∧ 0 ≤ q.e.lo ∧ 0 ≤ q.f.lo ∧ 0 ≤ q.g.lo ∧
  (0 < q.u → 0 < q.v →
    let k := (q.u-1)+(q.v-1)
    pair q.n0 k q.a q.b ∧ pair q.n1 k q.d q.e ∧ pair q.n2 k q.f q.g)

instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe pair; infer_instance

def plan : Mixed.Plan := (Values.call ⟨0,0,0,0,0,0⟩).plan 25
def plans : List (Nat × Mixed.Plan) := [(17,Forest.allocPlan 3 25),(28,plan)]

def Connected (p : Schema.Program) :=
  (Forest.callSites p).map (fun s => (s.site,Forest.binding p s)) =
    plans.map (fun c => (c.1,some c.2))

end Makoto.S1.SplitMix
