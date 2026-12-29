import FixedRounds
open Norito.Native.FixedRounds
namespace @0@
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def machineWords : List Nat := [@1@]
def machine : Array Op := (lift machineWords).getD #[]
def unknownEntry : Abs := ⟨none,none,none⟩
theorem exactCount : checked machine @2@ 0 unknownEntry = true := by decide +kernel
theorem allInputs (initial : Concrete) (oracle : Nat → Nat × Nat) :
    returns machine oracle @2@ 0 initial = true :=
  sound machine oracle @2@ 0 unknownEntry initial (by simp [unknownEntry,CoversRegs,Covers]) exactCount

-- Turn the first B.NE into a branch to its own PC. Show the changed machine
-- reaches the branch with Z clear and then cannot return under any data effects.
def mutated : Array Op := (lift [@3@]).getD #[]
theorem mutatedBranch : mutated[@4@]? = some (.bne @4@) := by decide +kernel
def walk : Nat → (Nat × Concrete) → Option (Nat × Concrete)
  | 0, s => some s
  | n+1, (p,s) => do
    let o ← mutated[p]?
    guard (o != .ret)
    walk n (concreteStep o p s (0,0))
theorem reached : ((walk @4@ (0,⟨0,0,false⟩)).map (fun (p,s) => (p,s.z))) =
    some (@4@,false) := by decide +kernel
theorem stuck (s : Concrete) (z : s.z = false) (oracle : Nat → Nat × Nat) (fuel : Nat) :
    returns mutated oracle fuel @4@ s = false := by
  induction fuel with
  | zero => rfl
  | succ n ih => simpa [returns, mutatedBranch, concreteStep, z] using ih
end @0@
