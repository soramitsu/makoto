import Agreement
import CarryExecution

namespace NiuePay.A64
open NiuePay.Batch

/-- Equality is on projected entry, loop and return transitions. Private
stack bytes, flags, instruction counts and timing are not observations. -/
theorem sameTransitions :
    carryDecodedMachine carryBytes = decodedMachine linkedBytes := by
  funext n t rows
  rw [carryDecoded, decoded]

/-- Both binaries and both Core translations return the same outcome,
including the exact accepted prefix on refusal. -/
theorem fourWay (n : Lengths) (t : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, BatchPost n t rows out ∧
      ∀ m ∈ [coreMachine, carryMachine, decodedMachine linkedBytes, carryDecodedMachine carryBytes],
        (m n t rows).returns .entry out ∧
        (∀ other, (m n t rows).returns .entry other → out = other) := by
  obtain ⟨out, c, b, uc, ub, post⟩ := coreExecution n t rows size
  refine ⟨out, post, ?_⟩
  rw [carryCore, sameTransitions]
  intro m member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h <;> subst m
  · exact ⟨c, uc⟩
  · exact ⟨c, uc⟩
  · exact ⟨b, ub⟩
  · exact ⟨b, ub⟩

theorem bothMillion {n : Lengths} {rows : List Row} {final : Totals}
    (size : rows.length = n.kind.toNat) (million : rows.length = 1000000)
    (calls : Runs (carryDecodedMachine carryBytes) n rows blank measuredRanges final) :
    Runs (decodedMachine linkedBytes) n rows blank measuredRanges final ∧
    Runs carryMachine n rows blank measuredRanges final ∧
    Exact step blank rows ⟨final, n.kind, 0⟩ ∧ (∀ r ∈ rows, r.valid) ∧
    Sums blank final (fun weight => (rows.map weight).sum) ∧
    wide final.ch final.cl + wide final.wh final.wl = wide final.sh final.sl := by
  rw [sameTransitions] at calls
  rw [carryCore]
  exact ⟨calls, executedMillion size million calls⟩

#print axioms sameTransitions
#print axioms fourWay
#print axioms bothMillion
end NiuePay.A64
