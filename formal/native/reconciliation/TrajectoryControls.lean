import TrajectoryBridges
import Call00Page00
import Call00Edges

/-! Fail-closed checks. The equality proofs exercise real table values,
the actual entry and the first body, not an example instruction set. -/
namespace NiuePay.Trajectory.Controls
open Call00Page00
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 200000000

def sample : Image := fun _ => data0

theorem holes :
    memory sample 0 0x201f0bdbf = none ∧
    memory sample 0 (0x20285ee00+8000000) = none ∧
    memory sample 0 (base+4096) = none ∧
    memory sample 0 (0x208f0bdc0+1000000) = none ∧
    storeOK (base-1) 8 = false ∧ storeOK (base+4095) 2 = false ∧
    (reader data0 0 (0x20285ee00+2040) 16).2 = false := by decide +kernel

theorem changed :
    (Listed imageCode [(0x1001b89d0,0xd10703fe)] = false) ∧
    imageCode start.1.pc = none ∧ imageCode (state0.pc+1) = none ∧
    outside 96 (point Call00Edges.entry) = none ∧
    cpu sample 0 ({start.1 with pc := 0x340000000},start.2) = none := by decide +kernel

theorem invalidRow :
    inspect {data0 with flags := 0} ⟨43,16900,16686,214,213,436,3190⟩ = false ∧
    inspect data0 ⟨43,16900,16686,214,213,436,3191⟩ = false := by decide +kernel

theorem notAdjacent :
    matchFrame state0 state1 = false ∧
    matchFrame state1 {state1 with stack := state1.stack+1} = false ∧
    matchFrame state1 {state1 with ok := false} = false ∧
    matchFrame state1 {state1 with regs := {state1.regs with r64 := state1.regs.r64+1}} = false :=
  by decide +kernel

#print axioms holes
#print axioms changed
#print axioms invalidRow
#print axioms notAdjacent
end NiuePay.Trajectory.Controls
