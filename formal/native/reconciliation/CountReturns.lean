import CountExecution
import GroupedReturns

/-!
Transport the last-edge decomposition through the proven machine equality.
Only the reader and the abstract call chain are shared. The observation
supplied to everyCall must establish its claim about the Count machine.
-/
namespace NiuePay.A64.Count
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192

abbrev Reader := Grouped.Reader
abbrev Observed := Grouped.Observed

variable {n : Lengths} {caller : Totals} {read : Reader} {out : Outcome Totals}
  {base : Bases} {tp sp : Word} {m last : Memory} {ranges : List (Word × Word)}

attribute [local irreducible] machine entry iteration Grouped.machine

/-- The same reader supplies the row at the reached Count head and
throughout the path that leads to it. Direct returns require no row. -/
theorem lastEdge (run : (machine n caller read).returns .entry out) :
    entry n caller = some (.done out) ∨
    ∃ fast i t r, (machine n caller read).path .entry (.head fast i t) ∧
      read i t = some r ∧ iteration fast n i t r = some (.ret out) := by
  rw [machineEq] at run
  rw [entryEq, machineEq, iterationEq]
  exact Grouped.lastEdge run

/-- Apply the Count-specific observation at every range, retaining the
exact memory after each write as the next call's initial memory. -/
theorem everyCall
    {test : Lengths → Totals → Reader → Memory → Word → Outcome Totals → Prop}
    (observe : ∀ {shape t reader mem p result}, shape.valid → Represents mem p t →
      (machine shape t reader).returns .entry result → test shape t reader mem p result)
    (input : Represents m tp caller) (calls : Calls base n tp sp m ranges last) :
    Observed test base n tp sp m ranges last := by
  refine Grouped.everyCall (test := test) ?_ input (sameCalls.mp calls)
  intro shape t reader mem p result valid rep run
  rw [← machineEq] at run
  exact observe valid rep run

#print axioms lastEdge
#print axioms everyCall
end NiuePay.A64.Count
