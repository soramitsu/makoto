    (tr : Trace top top @1@ ws_@0@ old new) :
    ∀ j : Int, 0 ≤ j → j<8 → new (top+(@2@)+j)=old (top+(@2@)+j) :=
  intact (by decide +kernel) (Or.inr (by omega)) safe_@0@ tr
