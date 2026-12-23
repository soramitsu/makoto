import ScatterMixRun
import SignedSliceRows
import WideMixRelease

/-! A pair of nested countdowns. Each visit computes two positions, calls
the wide helper, then tests a byte of its first writable root to decide
whether to call again. Both sites use the same list of upper bounds. -/
namespace Makoto.S1.Woven
open Forest (size)
open SignedScale (Word)

structure Shape where
  sizes : List Nat
  ends : List Nat
  u : Nat
  v : Nat
  low : Int
  high : Int
  threshold : Nat

abbrev Shape.n (q : Shape) := q.sizes.length
abbrev Shape.stop (q : Shape) (j : Nat) := size q.ends j
def Shape.first (q : Shape) := q.n+16
def Shape.flag (q : Shape) := q.first+2+2*q.n
def Shape.second (q : Shape) := q.flag+3

def Shape.Bounded (q : Shape) :=
  3 ≤ q.n ∧ q.ends.length = q.n ∧ q.u < 2^63 ∧ q.v < 2^63 ∧
  (SignedSlice.Bounds.mk q.low q.high).Ordered ∧ q.threshold < 256 ∧
  (∀ m ∈ q.sizes, m ≤ 65535) ∧ (∀ m ∈ q.ends, m < 2^64)

def Shape.Safe (q : Shape) := 0 < q.u → 0 < q.v →
  ↑q.v - 1 ≤ q.low ∧ ∀ j ∈ List.range q.n,
    q.high + ↑q.u - 1 < ↑(q.stop j) ∧ q.stop j ≤ size q.sizes j

instance (q : Shape) : Decidable q.Bounded := by
  unfold Shape.Bounded SignedSlice.Bounds.Ordered
  infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance

def place (a b : Nat) (c : Int) := (a : Int) - b + c

structure Room (q : Shape) (k : Int) : Prop where
  nonneg : 0 ≤ k
  fits : ∀ j < q.n, k < ↑(q.stop j) ∧ q.stop j ≤ size q.sizes j

variable {q : Shape} {a b : Nat} {c k : Int}

theorem Shape.room (ok : q.Safe) (x : a < q.u) (y : b < q.v)
    (l : q.low ≤ c) (h : c ≤ q.high) : Room q (place a b c) ∧ Room q c := by
  obtain ⟨lo,all⟩ := ok (by omega) (by omega)
  unfold place
  constructor <;> constructor
  all_goals first | omega | (intro j lt; have := all _ (List.mem_range.mpr lt); omega)

theorem Room.small (r : Room q k) (bound : q.Bounded) : Word k := by
  have lt : 0 < q.n := Nat.lt_of_lt_of_le (by decide) bound.1
  have s := Forest.array_size_bound bound.2.2.2.2.2.2.1 lt
  have := r.fits _ lt
  have := r.nonneg
  unfold Word
  omega

theorem Room.word (r : Room q k) (bound : q.Bounded) : Projection.Word 64 k := by
  have := r.small bound
  have := r.nonneg
  unfold Word at *
  unfold Projection.Word
  omega

def pair (n site dst : Nat) :=
  [(site,Forest.allocPlan n dst),(site+2+n,ScatterMix.plan n id dst)]
def Shape.plans (q : Shape) := pair q.n 16 q.first ++ pair q.n (23+q.n) q.second
def Connected (q : Shape) (p : Schema.Program) :=
  (Forest.callSites p).map (fun s => (s.site,Forest.binding p s)) =
    q.plans.map (fun s => (s.1,some s.2))

end Makoto.S1.Woven
