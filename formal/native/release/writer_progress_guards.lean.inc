namespace Norito.Release.WriterFixtures
open Norito.Release.Acyclic

-- Transport the checked rank to the actual conditional instruction. Its
-- success arm is selected by execution of the native cookie reload sequence.
theorem transport {src dst : Nat → Option Op} {pick : List Nat → Nat → Bool} {leaf : List Nat → Nat → Nat → Nat → Prop}
    (matchOp : ∀ h p op, src p = some op → dst p = some op ∨
      ∃ q d, op = .go q ∧ dst p = some (.choose q d) ∧ pick h p = true)
    {h p n} (run : Returns src pick leaf h p n) : Returns dst pick leaf h p n := by
  induction run with
  | ret op =>
    rcases matchOp [] _ _ op with same | ⟨_,_,bad,_,_⟩
    · exact .ret same
    · cases bad
  | @go h p q n op _ ih =>
    rcases matchOp h _ _ op with same | ⟨q,d,shape,original,taken⟩
    · exact .go same ih
    · cases shape
      exact .choose original (by simpa only [taken,if_true] using ih)
  | choose op _ ih =>
    rcases matchOp [] _ _ op with same | ⟨_,_,bad,_,_⟩
    · exact .choose same ih
    · cases bad
  | call op _ _ sub afterCall =>
    rcases matchOp [] _ _ op with same | ⟨_,_,bad,_,_⟩
    · exact .call same sub afterCall
    · cases bad
  | leafCall op sub _ afterCall =>
    rcases matchOp [] _ _ op with same | ⟨_,_,bad,_,_⟩
    · exact .leafCall same sub afterCall
    · cases bad
  | leafTail op sub =>
    rcases matchOp [] _ _ op with same | ⟨_,_,bad,_,_⟩
    · exact .leafTail same sub
    · cases bad

end Norito.Release.WriterFixtures
