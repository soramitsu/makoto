def events@0@ @2@ (a b : LiteralWrite.W) : List Event :=
@4@
def actual@0@ @2@ : List (Nat × Bool) :=
@5@
theorem operands@0@ @2@ : actual@0@ @1@ = eval@0@ @1@ := rfl
theorem replay@0@ @2@ (a b : LiteralWrite.W) (path : actual@0@ @1@ = fixed@0@) :
    sites env start raw @3@ start (actual@0@ @1@) = some ((events@0@ @1@ a b).map Event.pc) := by
  rw [path]; change sites env start raw @3@ start fixed@0@ = some @6@; decide +kernel
theorem bounds@0@ @2@ (a b : LiteralWrite.W) (ok : valid @1@ = true)
    (path : actual@0@ @1@ = fixed@0@) (ha : a.toNat+2 < 2^64) (hb : b.toNat+2 < 2^64) :
    ∀ e ∈ events@0@ @1@ a b, fits out cap a b e := by
@7@  intro e mem; simp [events@0@] at mem@8@
