import DataGoalReturn
import DataCallPlaces

/-! The rules for the arguments of calls that leave nothing to prove: values in
    order, or loans of places that need no comparison of indices. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false

variable {one two : Calls.Rule}

/-- The second rule where the first refuses. -/
def otherwise (one two : Calls.Rule) : Calls.Rule := fun p f st g args =>
  match one p f st g args with
  | some u => some u
  | none => two p f st g args

theorem otherwiseCases {p : Program} {f g : Func} {st u : Static.St} {args : List Arg} (ok : otherwise one two p f st g args = some u) :
    one p f st g args = some u ∨ two p f st g args = some u := by
  unfold otherwise at ok
  split at ok
  · rename_i eq; cases ok; exact .inl eq
  · exact .inr ok

theorem otherwiseLend (first : Lawful one) (second : Lawful two) : Lawful (otherwise one two) where
  asks nat ok need := (otherwiseCases ok).elim (fun ok => first.asks nat ok need) fun ok => second.asks nat ok need
  ok ty own models sig ok far need := (otherwiseCases ok).elim (fun ok => first.ok ty own models sig ok far need)
    fun ok => second.ok ty own models sig ok far need

def handed : Calls.Rule := otherwise Calls.values Calls.sure

theorem handedLend : Lawful handed := otherwiseLend Calls.valuesLend Calls.sureLend

#print axioms handedLend
end Makoto.S1.Raw.Full.Goal
