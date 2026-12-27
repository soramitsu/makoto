import DataCallPlaces

/-! Preserve value calls and admit loans checked by the general place
    rule. A literal has no caller location and therefore needs no
    restoration. The checker handles it separately from shared places. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false

def borrow : Calls.Rule := fun p f st g args =>
  match Calls.values p f st g args with
  | some u => some u
  | none => Calls.sureWith true p f st g args

variable {p : Schema.Program} {f g : Func} {st u : Static.St} {args : List Arg}

theorem ofValues (ok : Calls.values p f st g args = some u) : borrow p f st g args = some u := by
  simp [borrow,ok]

private theorem routes (ok : borrow p f st g args = some u) :
    Calls.values p f st g args = some u ∨ Calls.sureWith true p f st g args = some u := by
  unfold borrow at ok
  split at ok
  · rename_i eq
    exact .inl (eq.trans ok)
  · exact .inr ok

theorem borrowLend : Calls.Lends borrow fun _ _ _ _ _ => True where
  asks := by
    intro p f g st u s args nat ok _
    rcases routes ok with val | loan
    · exact Calls.valuesLend.asks nat val trivial
    · exact (Calls.sureWithLend true).asks nat loan trivial
  ok := by
    intro p f g st u s args closed ty model frame ok clear _
    rcases routes ok with val | loan
    · exact Calls.valuesLend.ok closed ty model frame val clear trivial
    · exact (Calls.sureWithLend true).ok closed ty model frame loan clear trivial

#print axioms ofValues
#print axioms borrowLend
end Makoto.S1.HostLive.StaticFlow
