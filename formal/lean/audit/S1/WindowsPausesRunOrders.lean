import WindowsPausesRunScript

/-! The worker starts after a yield or the blocked join. For k yields
    the k+1 candidate orders differ at the first worker decision.
    A concrete seed is still needed to witness a particular order. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- The initial three decisions are spawn, switch and either the
    first yield or the consuming join. Index k means every yield
    resumed the caller before the worker ran. -/
def turns (k : Nat) (r : JoinResults) (j : Nat) : List Nat :=
  List.replicate (j+3) 1 ++ List.replicate (workerTape r).length 2 ++
    List.replicate ((parentTape k r).length - (j+3)) 1

def orders (k : Nat) (r : JoinResults) := (List.range (k+1)).map (turns k r)

def leading : List Nat → Nat
  | 1::xs => leading xs + 1
  | _ => 0

def acceptedOrder (k : Nat) (r : JoinResults) (ids : List Nat) : Bool :=
  let j := leading ids - 3
  decide (0 < (workerTape r).length ∧ j ≤ k ∧ ids = turns k r j)

variable {k j : Nat} {r : JoinResults} {ids : List Nat}

theorem leadingOnes (n : Nat) (xs : List Nat) :
    leading (List.replicate n 1 ++ 2 :: xs) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,leading,ih]

theorem workerAt (active : 0 < (workerTape r).length) (k j : Nat) :
    leading (turns k r j) = j+3 := by
  unfold turns
  cases len : (workerTape r).length with
  | zero => omega
  | succ n =>
    rw [List.append_assoc,show List.replicate (n+1) 2 = 2 :: List.replicate n 2 from List.replicate_succ,List.cons_append]
    exact leadingOnes _ _

theorem candidates (active : 0 < (workerTape r).length) (k : Nat) :
    (orders k r).length = k+1 ∧ (orders k r).Nodup := by
  refine ⟨by simp [orders],?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb lt eq
  simp only [orders,List.getElem_map,List.getElem_range] at eq
  have same := congrArg leading eq
  rw [workerAt active,workerAt active] at same
  exact Nat.ne_of_lt lt (Nat.add_right_cancel same)

theorem acceptedOrderIff : acceptedOrder k r ids = true ↔
    0 < (workerTape r).length ∧ ∃ j, j ≤ k ∧ ids = turns k r j := by
  simp only [acceptedOrder,decide_eq_true_eq]
  constructor
  · rintro ⟨active,le,same⟩
    exact ⟨active,_,le,same⟩
  rintro ⟨active,j,le,rfl⟩
  rw [workerAt active,Nat.add_sub_cancel]
  exact ⟨active,le,rfl⟩

#print axioms leadingOnes
#print axioms workerAt
#print axioms candidates
#print axioms acceptedOrderIff
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
