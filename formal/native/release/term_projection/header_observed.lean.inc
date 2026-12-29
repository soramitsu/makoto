import HeaderWire
import Std.Tactic.BVDecide
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace Norito.Release.HeaderContract
OBSERVED_BODY
theorem observedAgrees (w s : Nat → BitVec 8) (c n m : BitVec 64) :
    (observed w s c n m).1 && ((observed w s c n m).2 == wireReply w s c n m) = true := by
  unfold observed wireReply valid tagLayout pack
  simp only [word, List.range_succ, List.range_zero, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true, Bool.true_and, Nat.reduceAdd, Nat.reduceMul]
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})
end Norito.Release.HeaderContract
AXIOM_AUDIT
run_cmd checkCoreAxioms `Norito.Release.HeaderContract.observedAgrees true
