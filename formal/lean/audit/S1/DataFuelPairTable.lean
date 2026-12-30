import HostPair
import DataFuelPairArithmetic

/-! Replay both independent scratch proofs and the caller checks on
    the decoded Pair table, using the existing array recipes. -/
namespace Makoto.S1.Raw.Full.Goal.PairRows.Reader
open Schema HostLive
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem parse1 : "1".toInt? = some 1 := Int.toInt?_repr 1
theorem parse3 : "3".toInt? = some 3 := Int.toInt?_repr 3
theorem parse4 : "4".toInt? = some 4 := Int.toInt?_repr 4
theorem parse16 : "16".toInt? = some 16 := Int.toInt?_repr 16
attribute [local cbv_eval] parse0 parse1 parse3 parse4 parse7 parse16 parse23

theorem checkedTable : Package.table ArrayRecipe.replay program rows = true := by cbv
theorem callsChecked : Calls.accepts handed program = true := by cbv
theorem acyclic : layered program = true := by cbv
theorem hosts : Machine.VC.NoHostBodies program = true := by cbv
theorem alloc : HostReserve.Bridge.declarations program = true := by cbv

#print axioms checkedTable
#print axioms callsChecked
#print axioms acyclic
#print axioms hosts
#print axioms alloc
end Makoto.S1.Raw.Full.Goal.PairRows.Reader
