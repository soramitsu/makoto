
namespace Norito.Release.ArrayReadProgress
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def linked : Array Nat := #@0@
def mutation : Array Nat := linked.set! 69 @2@

def decode (ws : Array Nat) : Option CopyBranch := do
  guard (ws.size == 76 && ws.set! 69 @1@ == linked)
  let mode ← match ws[69]? with
    | some @1@ => some CopyBranch.direct
    | some @2@ => some CopyBranch.self
    | _ => none
  guard (qualified ws mode)
  return mode

theorem decoded : decode linked = some .direct := by decide +kernel
theorem changed : decode mutation = some .self := by decide +kernel

theorem nativeTrace (a : Args) (s : State) : ∃ arm ∈ arms .direct,
    arm.indices.head? = some s.pc ∧ arm.destination = (step .direct a s).dest ∧
    arm.indices.length = (step .direct a s).cost ∧ follows linked arm.destination arm.indices = true := by
  have checked : qualified linked .direct = true := by decide +kernel
  obtain ⟨row,mem,test⟩ := List.any_eq_true.mp (stepCertified .direct a s)
  have path := List.all_eq_true.mp checked row mem
  simp only [Bool.and_eq_true,beq_iff_eq] at test path
  exact ⟨row,mem,test.1.1,test.1.2,path.1.2.trans test.2,path.2⟩

def uniform := 123*(2^64-1)+37

theorem nativeFinishes (a : Args) : decode linked = some .direct ∧
    ∃ n v, Runs .direct a .entry n v ∧ n ≤ cap a ∧ n ≤ uniform := by
  obtain ⟨n,v,run,le⟩ := entry a
  have fit := a.count.isLt
  exact ⟨decoded,n,v,run,le,by unfold cap at le; unfold uniform; omega⟩

theorem mutationFromEntry {n v} : ¬Runs .self witness .entry n v := by
  intro r
  cases r with
  | ret h => rw [reachesMutation.1] at h; contradiction
  | more h r =>
    rw [reachesMutation.1] at h; cases h
    cases r with
    | ret h => rw [reachesMutation.2.1] at h; contradiction
    | more h r =>
      rw [reachesMutation.2.1] at h; cases h
      cases r with
      | ret h => rw [reachesMutation.2.2.1] at h; contradiction
      | more h r =>
        rw [reachesMutation.2.2.1] at h; cases h
        exact mutationNeverReturns r

end Norito.Release.ArrayReadProgress
open Lean Norito.Release.ArrayReadProgress in
run_cmd do
  for n in [``nativeFinishes,``stepCertified,``headerAddressInRange,``copyAddressInRange,``nativeTrace,``changed,``mutationFromEntry] do
    for a in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"
#print axioms Norito.Release.ArrayReadProgress.nativeFinishes
#print axioms Norito.Release.ArrayReadProgress.mutationFromEntry
