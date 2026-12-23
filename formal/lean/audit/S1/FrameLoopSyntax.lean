import ForestDecodePlans

/-! A stable index names a byte in one of the two mutable arguments.
The other input is the number of attempts. The loop invariant compares
the cut value of the byte with the function-entry snapshot. -/
namespace Makoto.S1.FrameLoop

structure Shape where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  l : Nat
  m : Nat
  cap : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  box : Bool
  offset : Nat
  pre : Nat
  post : Nat

def Shape.sizes (q : Shape) := [q.n0,q.n1,q.n2]
def Shape.call (q : Shape) : Forest.Call := ⟨⟨0,q.a,q.b⟩,⟨1,q.c,q.d⟩,⟨2,q.e,q.f⟩⟩
def Shape.root (q : Shape) := if q.box then 2 else 0
def Shape.range (q : Shape) := if q.box then q.call.c else q.call.a

def Shape.Bounded (q : Shape) :=
  (∀ n ∈ q.sizes, n ≤ 65535) ∧ q.l < 2^64 ∧ q.m < 2^64 ∧ q.cap < 2^64 ∧
  q.call.Bounded 3 ∧ 0 < q.pre ∧ q.pre < 256 ∧ q.post < 256

def Shape.Off (q : Shape) := q.offset < q.range.lo ∨ q.range.hi ≤ q.offset

def Shape.Safe (q : Shape) :=
  q.l + q.offset < Forest.size q.sizes q.root ∧ q.m ≤ q.cap ∧
    (0 < q.cap → q.call.Fits q.sizes q.l ∧ q.Off) ∧ q.pre ≤ q.post

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe Shape.Off; infer_instance

def plans (q : Shape) := [(5,Forest.allocPlan 3 9),(16,q.call.plan 9)]
def Connected (p : Schema.Program) (q : Shape) :=
  (Forest.callSites p).map (fun s => (s.site,Forest.binding p s)) =
    (plans q).map (fun c => (c.1,some c.2))

theorem Shape.root_lt (q : Shape) : q.root < 3 := by unfold root; split <;> decide

end Makoto.S1.FrameLoop
