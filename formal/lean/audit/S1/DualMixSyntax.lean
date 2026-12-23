import DualSliceSyntax
import ForestDecodePlans

/-! The three distinct roots have the same fixed length. The three
loans use the same dynamically selected window. The two endpoints
are calculated independently before the allocation is attempted. -/
namespace Makoto.S1.DualMix
open SignedSlice (Bounds)

structure Shape where
  n : Nat
  start : Bounds
  step : Bounds
  delta : Bounds
  finish : Bounds
  stride : Bounds
  shift : Bounds

def Shape.domain (q : Shape) : DualSlice.Shape :=
  ⟨q.n,0,0,q.start,q.step,q.delta,q.finish,q.stride,q.shift⟩

def Shape.Bounded (q : Shape) := q.domain.Bounded
def Shape.Safe (q : Shape) := q.domain.Safe
def Shape.Corners (q : Shape) := q.domain.Corners
instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Corners := by unfold Shape.Corners; infer_instance

def windows (l h : Nat) : Forest.Call := ⟨⟨0,l,h⟩,⟨1,l,h⟩,⟨2,l,h⟩⟩

-- The dynamic endpoints occupy runtime slots. The plan itself uses
-- only their locations, fixed at the three RangeCheck instructions.
def plans : List (Nat × Mixed.Plan) :=
  [(6,Forest.allocPlan 3 16),(17,(windows 0 0).plan 16)]

def Connected (p : Schema.Program) :=
  (Forest.callSites p).map (fun s => (s.site,Forest.binding p s)) =
    plans.map (fun c => (c.1,some c.2))

end Makoto.S1.DualMix
