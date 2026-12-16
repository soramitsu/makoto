import DeltaStream

/-!
The observable loop cuts for deferred maintenance. A loop cut records
the next input index and the twelve live words. On the fast path the
collected and waived pairs hold increments relative to the opening
totals. Only an exit publishes them.
-/
namespace NiuePay.A64.Deferred
open NiuePay.Batch NiuePay.Batch.DeltaLedger

inductive Cut where
  | done (out : Outcome Totals)
  | loop (fast : Bool) (i : Word) (d : Totals)

def entrySpec (n : Lengths) (s : Totals) : Cut :=
  if n.valid then
    if n.kind = 0 then .done ⟨s, 0, 0⟩
    else if guardOK s n.kind then .loop true 0 (initial s)
    else .loop false 0 s
  else .done ⟨s, 0, 7⟩

def fastSpec (n : Lengths) (s d : Totals) (i : Word) (r : Row) : Cut :=
  if code r = 0 then
    if i + 1 = n.kind then .done ⟨publish s (advance d r) n.kind, n.kind, 0⟩
    else .loop true (i + 1) (advance d r)
  else .done ⟨publish s d i, i, code r⟩

def slowSpec (n : Lengths) (d : Totals) (i : Word) (r : Row) : Cut :=
  let (next, rc) := step d r
  if rc = 0 then
    if i + 1 = n.kind then .done ⟨next, n.kind, 0⟩
    else .loop false (i + 1) next
  else .done ⟨next, i, rc⟩

end NiuePay.A64.Deferred
