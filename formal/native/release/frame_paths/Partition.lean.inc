@0@import HeaderGuardsPlain
import HeaderGuardsPadded
import Lean
import Std.Tactic.BVDecide
namespace @1@
set_option linter.unusedVariables false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
@2@theorem partition @3@ (hdr schemaHdr : BitVec 64) (schemaValue : BitVec 128) (h : valid @4@ = true) :
  @5@ := by
@6@  simp only [valid,offset,size,@7@HeaderGuardsPlain.valid,HeaderGuardsPadded.valid, List.cons.injEq, Prod.mk.injEq, eq_self, true_and, and_true] at *
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 600})
end @1@
namespace @1@.Audit
@8@
run_cmd checkCoreAxioms `@1@.partition true
end @1@.Audit
