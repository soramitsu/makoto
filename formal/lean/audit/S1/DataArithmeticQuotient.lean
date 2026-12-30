import DataArithmeticDecision

/-! A positive literal divisor is monotone on all signed dividends.
    Transfer both interval endpoints through the established quotient assignment. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def learnDivision (s : Bands.Table) : Term → Bands.Table
  | .bin .eq a (.bin .div x (.int m)) =>
    if 0 < m then
      match Bands.inferBand s x with
      | some r => Bands.record s a ⟨r.lo/m,r.hi/m⟩
      | none => s
    else s
  | t => Bands.learnCase s t

def divided (g : Obligation) :=
  Bands.prove (g.hyps.foldl learnDivision []) (Bands.ordered g.claim)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Bands.Table}
    {t : Term} {g : Obligation}

theorem learned (known : Bands.Sound p ρ s) (yes : t.holds p ρ) :
    Bands.Sound p ρ (learnDivision s t) := by
  unfold learnDivision
  split
  · split
    · rename_i pos
      split
      · rename_i found
        have range := Bands.inferred known found
        apply Bands.recorded known
        rw [Term.holdsEq.mp yes]
        exact ⟨Int.ediv_le_ediv pos range.1,Int.ediv_le_ediv pos range.2⟩
      exact known
    exact known
  exact Bands.learnedCase known yes

theorem propagated {ts : List Term} (known : Bands.Sound p ρ s)
    (facts : Receipts.Agreement.TrueAt p ρ ts) : Bands.Sound p ρ (ts.foldl learnDivision s) := by
  induction ts generalizing s with
  | nil => exact known
  | cons a ts ih =>
    exact ih (learned known (facts a (by simp))) fun t m => facts _ (List.mem_cons_of_mem _ m)

theorem boundedValue (ok : divided g = true) : g.Valid p := by
  intro ρ _ facts
  have start : Bands.Sound p ρ [] := fun _ _ hit => by contradiction
  exact (Bands.converted _).mp (Bands.proved (propagated start facts) ok)

#print axioms learned
#print axioms propagated
#print axioms boundedValue
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
