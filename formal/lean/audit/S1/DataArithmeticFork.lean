import DataArithmeticIntervals

/-! Evaluate both explicit Boolean alternatives in source order.
    Instantiate a conditional premise only under its exact antecedent. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def fire (x : Term) : Term → Term
  | .bin .imp a b => if a == x then b else .bin .imp a b
  | t => t

def arm (g : Obligation) (x : Term) : Obligation :=
  {g with hyps := x :: g.hyps.map (fire x)}

def both (run : Obligation → Bool) (g : Obligation) : Term → Bool
  | .bin .or a b => run (arm g a) && run (arm g b)
  | _ => false

def fork (leaf : Obligation → Bool) : Nat → Obligation → Bool
  | 0,g => leaf g
  | k+1,g =>
    leaf g || ((g.hyps.reverse.filter Splicing.boolSplit).take 1).any (both (fork leaf k) g)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation}
    {x t : Term} {run : Obligation → Bool} {n : Nat}

theorem fired (given : x.holds p ρ) (yes : t.holds p ρ) : (fire x t).holds p ρ := by
  unfold fire
  split
  · split
    · rename_i eq
      cases beq_iff_eq.mp eq
      exact yes given
    exact yes
  exact yes

theorem enabled (facts : Receipts.Agreement.TrueAt p ρ g.hyps) (yes : x.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (arm g x).hyps := by
  intro h mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact yes
  obtain ⟨a,known,rfl⟩ := List.mem_map.mp rest
  exact fired yes (facts a known)

theorem forked (validLeaf : ∀ {h}, run h = true → h.Valid p) (ok : fork run n g = true) :
    g.Valid p := by
  induction n generalizing g with
  | zero => exact validLeaf ok
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with now | later
    · exact validLeaf now
    intro ρ typed facts
    obtain ⟨a,mem,hit⟩ := List.any_eq_true.mp later
    have yes := facts a (List.mem_reverse.mp (List.mem_filter.mp (List.mem_of_mem_take mem)).1)
    unfold both at hit
    split at hit <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hit
    rw [Term.holdsOr] at yes
    rcases yes with left | right
    · exact ih l ρ typed (enabled facts left)
    exact ih r ρ typed (enabled facts right)

#print axioms fired
#print axioms enabled
#print axioms forked
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
