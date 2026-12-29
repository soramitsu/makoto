    (disjoint : result+@3@ ≤ top-@1@ ∨ top ≤ result) (tr : Trace top result @1@ ws_@0@ old new) :
    ∀ j : Int, 0 ≤ j → j<8 → new (top+(@2@)+j)=old (top+(@2@)+j) :=
  intact (by decide +kernel) disjoint safe_@0@ tr
