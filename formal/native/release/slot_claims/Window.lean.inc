import FormatCases@0@
import LiteralMachine
namespace LiteralWindows@0@
open LiteralWrite FormatCases@0@
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
@3@inductive Run @2@ (a b : LiteralWrite.W) : List Event → Prop where
@4@theorem complete @2@ (a b : LiteralWrite.W) (ok : valid @1@ = true) :
    ∃ es, Run @1@ a b es := by
  rcases partition @1@ ok with h | h | h | h | h | h | h | h | h
@5@theorem savedBytes @2@ (a b : LiteralWrite.W) (ok : valid @1@ = true)
    (ha : a.toNat+2 < 2^64) (hb : b.toNat+2 < 2^64)
    (run : Run @1@ a b es) (effects : Effects es before after) (p : LiteralWrite.W)
    (separate : ∀ r, p.toNat < (loan out cap a b r).1.toNat ∨
      (loan out cap a b r).1.toNat + (loan out cap a b r).2.toNat ≤ p.toNat) : after p = before p := by
  apply preserves effects _ p separate; cases run with
@6@run_cmd FormatCases@0@.Audit.checkCoreAxioms `LiteralWindows@0@.complete false
run_cmd FormatCases@0@.Audit.checkCoreAxioms `LiteralWindows@0@.savedBytes false
end LiteralWindows@0@
