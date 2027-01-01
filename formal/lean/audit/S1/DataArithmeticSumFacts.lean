import DataArithmeticMidpoint

/-! Activate exact implications after the branch split, then use
    midpoint facts and nonnegative sums as additional comparison edges. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def active (g : Obligation) : Obligation :=
  {g with hyps := g.hyps ++ g.hyps.flatMap (Receipts.Agreement.fire g.hyps)}

def enlarge (n : Nat) (g : Obligation) : Obligation :=
  let es := Ranges.network (additional g)
  let pairs := ((g.claim :: g.hyps).flatMap sums).eraseDups
  {g with hyps := g.hyps ++ g.hyps.flatMap (midpoint g.hyps es n) ++ pairs.flatMap (sumBound es n)}

def check (n : Nat) (g : Obligation) :=
  let x := active (Receipts.Intervals.split g)
  stronger n (enlarge n x)

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
    {g : Obligation} {n : Nat}

theorem activated (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (active g).hyps := by
  intro h mem
  rcases List.mem_append.mp mem with old | more
  · exact facts _ old
  obtain ⟨a,known,hit⟩ := List.mem_flatMap.mp more
  exact Receipts.Agreement.fired facts (facts _ known) _ hit

theorem enlarged (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (enlarge n g).hyps := by
  have edges := Ranges.justified (introduced (g := g) facts)
  intro h mem
  rcases List.mem_append.mp mem with source | more
  · rcases List.mem_append.mp source with old | mid
    · exact facts _ old
    obtain ⟨a,known,hit⟩ := List.mem_flatMap.mp mid
    exact bisected facts edges (facts _ known) _ hit
  obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp more
  exact summed edges a _ hit

theorem correct (ok : check n g = true) : g.Valid p := by
  apply Receipts.Intervals.combined
  intro ρ typed facts
  exact strongerValid ok ρ typed
    (enlarged (g := active (Receipts.Intervals.split g)) (activated (g := Receipts.Intervals.split g) facts))

#print axioms activated
#print axioms enlarged
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Division
