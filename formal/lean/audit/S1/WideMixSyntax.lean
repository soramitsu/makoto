import ForestDecodePlans

/-! The first slice supplies a byte to the tail. The box supplies the
second slice. Every exclusive loan has a distinct caller array, checked
endpoint pair and formal. There is no fixed upper limit on arity. -/
namespace Makoto.S1.WideMix
open Forest (size allocPlan callSites binding)

structure Shape where
  sizes : List Nat
  ends : List Nat
  limit : Nat

abbrev Shape.n (q : Shape) := q.sizes.length
abbrev Shape.stop (q : Shape) (j : Nat) := size q.ends j

def Shape.Bounded (q : Shape) :=
  3 ≤ q.n ∧ q.ends.length = q.n ∧ q.limit < 2^64 ∧
  (∀ s ∈ q.sizes, s ≤ 65535) ∧ (∀ h ∈ q.ends, h < 2^64)

def Shape.Safe (q : Shape) :=
  ∀ j ∈ List.range q.n, q.limit < q.stop j ∧ q.stop j ≤ size q.sizes j

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance

def slots (n j : Nat) := n+4+2*j

def loan (n j : Nat) : Loans.Loan :=
  ⟨j,⟨j,[.range (slots n j) (slots n j+1)]⟩,j != 0,true⟩

def plan (n : Nat) : Mixed.Plan :=
  ⟨5,none,[(n,.move (n+3))],(List.range n).map (loan n),[]⟩

def plans (n : Nat) : List (Nat × Mixed.Plan) :=
  [(0,allocPlan n (n+2)),(n+2,plan n)]

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,binding p s)) =
    (plans q.n).map (fun c => (c.1,some c.2))

variable {q : Shape} {i j : Nat}

theorem Shape.room (ok : q.Safe) (low : i ≤ q.limit) (lt : j < q.n) :
    i < q.stop j ∧ q.stop j ≤ size q.sizes j :=
  let h := ok j (List.mem_range.mpr lt)
  ⟨Nat.lt_of_le_of_lt low h.1,h.2⟩

theorem Shape.stop_small (b : q.Bounded) (j : Nat) : q.stop j < 2^64 := by
  unfold stop size
  cases h : q.ends[j]? with
  | none => decide
  | some v => exact b.2.2.2.2 _ (List.mem_of_getElem? h)

end Makoto.S1.WideMix
