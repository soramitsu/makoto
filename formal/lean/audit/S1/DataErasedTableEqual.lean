import DataErasedTableEntry

/-! An equality supplied by a checked callee can pass through multiple
    temporary slots before the caller returns it. Follow the equalities
    in declaration order. Do not accept the claim until its two sides
    are connected by hypotheses of the actual generated question. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def extend (known : List Term) : Term → List Term
  | .bin .eq a b =>
    if b ∈ known then a::known else if a ∈ known then b::known else known
  | _ => known

def decideGoal (g : Obligation) : Bool :=
  Erased.scalar g || match g.claim with
  | .bin .eq a b => decide (a ∈ g.hyps.foldl extend [b])
  | _ => false

def validRows (rows : Rows) := rows.all fun item => item.2.all decideGoal

variable [Meaning] {p : Program} {ρ : Valuation} {v : Image}
    {known facts : List Term} {x : Term} {g : Obligation}

theorem extended (all : ∀ t ∈ known, t.val p ρ = v) (fact : x.holds p ρ) :
    ∀ t ∈ extend known x, t.val p ρ = v := by
  unfold extend
  split
  · rename_i a b
    rw [Term.holdsEq] at fact
    split
    · rename_i mem
      intro t seen
      rcases List.mem_cons.mp seen with rfl|inside
      · exact fact.trans (all _ mem)
      · exact all t inside
    split
    · rename_i mem
      intro t seen
      rcases List.mem_cons.mp seen with rfl|inside
      · exact fact.symm.trans (all _ mem)
      · exact all t inside
    · exact all
  · exact all

theorem connected (all : ∀ t ∈ known, t.val p ρ = v)
    (good : ∀ t ∈ facts, t.holds p ρ) :
    ∀ t ∈ facts.foldl extend known, t.val p ρ = v := by
  induction facts generalizing known with
  | nil => exact all
  | cons first rest ih =>
    exact ih (extended all (good first (.head _))) (fun t inside => good t (.tail _ inside))

theorem decided (ok : decideGoal g = true) : g.Valid p := by
  simp only [decideGoal,Bool.or_eq_true] at ok
  rcases ok with scalar|eq
  · exact Erased.proved scalar
  intro ρ _ hyps
  split at eq <;> try contradiction
  rename_i a b same
  rw [same,Term.holdsEq]
  exact connected (known := [b]) (v := b.val p ρ) (by simp) hyps a (of_decide_eq_true eq)

theorem checkedRows {rows : Rows} (ok : validRows rows = true) : All p rows := by
  intro item member g inside
  exact decided (List.all_eq_true.mp (List.all_eq_true.mp ok item member) g inside)

#print axioms connected
#print axioms decided
#print axioms checkedRows
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
