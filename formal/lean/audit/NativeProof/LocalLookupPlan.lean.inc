import LocalCaller
import LocalLimits

/-!
The caller computes whether to reserve before the mutation. Check this
decision against the requests from Core, the generated search and the
post-reservation bounds. The inputs contain no lookup answers.
-/
namespace NativeProof.LocalLookupPlan
open LocalCaller (Observation plan lookup)
open TableReplay (Input inputs reports)
open PlainDecision (choices)
open LocalFlags (flags)

def bounds (o : Observation) (i : Input) :=
  LocalLimits.row i.value.isSome o.index o.len o.target (o.flags i).ok

def comparisons := (plan.flatMap Observation.probes).filter (fun p => p.2.2 != 0)

theorem counts :
    plan.length = 35 ∧ (plan.flatMap Observation.steps).length = 46 ∧
    (plan.flatMap Observation.probes).length = 56 ∧ comparisons.length = 38 ∧
    (comparisons.map fun p => p.2.1.length).sum = 45 ∧
    (comparisons.filter fun p => p.2.2 == 2).length = 14 ∧
    (plan.filter (·.hit)).length = 16 ∧ (plan.filter (·.grows)).length = 12 := by
  decide +kernel

theorem schedule :
    plan.map Observation.index = choices ∧
    plan.map Observation.requests = reports.map TableReplay.Report.requests ∧
    List.zipWith Observation.flags plan inputs = flags ∧
    List.zipWith bounds plan inputs = LocalLimits.plan ∧
    plan.map (fun o => (o.slot,o.len,o.cap)) =
      HeaderPlan.plan.map (fun e => (e.slot,e.len,e.cap)) ∧
    (plan.all fun o => o.target ≤ 8) = true := by
  decide +kernel

def states := HistoryTable.initial :: reports.map TableReplay.decode

theorem earlier {n : Nat} {i : Input} (here : inputs[n]? = some i) :
    ∃ t, states[n]? = some t ∧ plan[n]? = some (lookup t i) := by
  have lt := (List.getElem?_eq_some_iff.mp here).choose
  have length : inputs.length ≤ states.length := by decide +kernel
  have valid := Nat.lt_of_lt_of_le lt length
  have old := List.getElem?_eq_getElem valid
  refine ⟨_, old, ?_⟩
  change (List.zipWith (fun x t => lookup t x) inputs states)[n]? = _
  rw [List.getElem?_zipWith, here, old]

theorem derived {n : Nat} {i : Input} {o : Observation}
    (here : inputs[n]? = some i) (observed : plan[n]? = some o) :
    choices[n]? = some o.index ∧
    flags[n]? = some (o.flags i) ∧
    LocalLimits.plan[n]? = some (bounds o i) ∧
    (reports[n]?.map TableReplay.Report.requests) = some o.requests := by
  obtain ⟨indexes, requests, decisions, tests, _⟩ := schedule
  have req := congrArg (fun xs => xs[n]?) requests
  simp only [List.getElem?_map, observed, Option.map_some] at req
  refine ⟨?_, ?_, ?_, req.symm⟩
  · rw [← indexes, List.getElem?_map, observed, Option.map_some]
  · rw [← decisions, List.getElem?_zipWith, observed, here]
  · rw [← tests, List.getElem?_zipWith, observed, here]

-- A malformed cursor can return the right Boolean on every miss.
def overshoot (o : Observation) : Observation :=
  if o.hit then o else {o with stop := o.stop + 1}

theorem invisible (o : Observation) :
    (overshoot o).index = o.index ∧ (overshoot o).hit = o.hit ∧
    (overshoot o).requests = o.requests := by
  by_cases h : o.hit <;> simp [overshoot, h, Observation.index, Observation.requests]

theorem misses :
    (plan.filter (fun o => (overshoot o).stop != o.stop)).length = 19 ∧
    ∀ o ∈ plan, o.hit = false → o.stop = o.len ∧ o.len < (overshoot o).stop := by
  decide +kernel

-- On a valid replacement the fallback computes the same offset.
-- The original predicate still differs on all six reached tests.
theorem fallback (i n : Nat) (inside : i < n) :
    (if i ≥ n then i else i % (n + if n = 0 then 1 else 0)) = LocalLimits.position i n ∧
    decide (i ≥ n) ≠ decide (i < n) := by
  have pos : n ≠ 0 := by omega
  simp [LocalLimits.position, inside, Nat.not_le.mpr inside, pos, Nat.mod_eq_of_lt inside]

run_cmd do
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``schedule
  checkNativeProofAxioms ``earlier
  checkNativeProofAxioms ``derived
  checkNativeProofAxioms ``invisible
  checkNativeProofAxioms ``misses
  checkNativeProofAxioms ``fallback

end NativeProof.LocalLookupPlan
