import ForestDecodePlans

/-! Two mutable roots retain distinct function-entry snapshots. Each loop
starts from j, with independent inductive bounds u and v. The three
slice arguments start from the moving sum i + n0 + n1. -/
namespace Makoto.S1.MultiFrame

structure Shape where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  l : Nat
  m : Nat
  u : Nat
  v : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  left : Nat
  right : Nat
  pre : Nat
  pre' : Nat
  post : Nat
  post' : Nat

namespace Shape

def sizes (q : Shape) := [q.n0,q.n1,q.n2]
def call (q : Shape) : Forest.Call := ⟨⟨0,q.a,q.b⟩,⟨1,q.c,q.d⟩,⟨2,q.e,q.f⟩⟩

def Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧ q.u < 2^64 ∧ q.v < 2^64 ∧
  q.call.Bounded 3 ∧ 0 < q.pre ∧ q.pre < 256 ∧ 0 < q.pre' ∧ q.pre' < 256

def Room (q : Shape) := q.l + q.left < q.n0 ∧ q.l + q.right < q.n2
def span (q : Shape) := (q.u-1) + (q.v-1)
def Live (q : Shape) := 0 < q.u ∧ 0 < q.v
def Apart (q : Shape) :=
  (q.left < q.a ∨ q.span + q.b ≤ q.left) ∧ (q.right < q.e ∨ q.span + q.f ≤ q.right)

def Safe (q : Shape) :=
  q.Room ∧ q.m ≤ q.u ∧ (0 < q.u → q.m ≤ q.v) ∧
    (q.Live → q.call.Fits q.sizes (q.l + q.span) ∧ q.Apart) ∧
    q.pre ≤ q.post ∧ q.pre' ≤ q.post'

instance (q : Shape) : Decidable q.Bounded := by unfold Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Safe Room Live Apart; infer_instance

end Shape

def plans (q : Shape) := [(12,Forest.allocPlan 3 14),(23,q.call.plan 14)]
def Connected (p : Schema.Program) (q : Shape) :=
  (Forest.callSites p).map (fun s => (s.site,Forest.binding p s)) =
    (plans q).map (fun c => (c.1,some c.2))

end Makoto.S1.MultiFrame
