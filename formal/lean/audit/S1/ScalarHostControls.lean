import ScalarHostSeries

/-! These controls leave the Rust result relation arbitrary. They
    distinguish the surviving signed coefficients, the original width,
    the order of branches and the verdict required for acceptance. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CoreVC.Native Bridge

variable {calls : RuntimeRefinement.Calls}

theorem exactCall {m : EvidenceReplay.Matrix} {ws : Weights} {c w : List Nat} {n : Nat}
    (made : build m ws = .invoke c w n) :
    Host calls m ws (.ok true) ↔ calls c w n (.ok (.returned (.bool true))) := by
  simp only [Host,made]
  constructor
  · rintro ⟨o,observed,result⟩
    rwa [← (accepting o).mp result.symm]
  · intro yes
    exact ⟨_,yes,rfl⟩

theorem selected :
    Host calls [[4,2],[-1,0]] [0,1] (.ok true) ↔
      calls [1,1,0,0,0,0] [1] 2 (.ok (.returned (.bool true))) :=
  exactCall (by decide +kernel)

theorem noneSelected :
    Host calls [[4,2],[-1,0]] [0,0] (.ok true) ↔
      calls [] [] 2 (.ok (.returned (.bool true))) :=
  exactCall (by decide +kernel)

theorem sign :
    Host calls [[-1]] [1] (.ok true) ↔
      calls [1,1,0] [1] 1 (.ok (.returned (.bool true))) :=
  exactCall (by decide +kernel)

theorem twoCalls (neg : calls [1,1,0] [1] 1 (.ok (.returned (.bool true))))
    (wide : calls [1,1,0,0,0,0] [1] 2 (.ok (.returned (.bool true)))) :
    Batch calls [[[-1]],[[4,2],[-1,0]]] [[1],[0,1]] :=
  .cons (sign.mpr neg) (.cons (selected.mpr wide) .nil)

theorem swapped :
    ¬Batch calls [[[-1]],[[4,2],[-1,0]]] [[0,1],[1]] :=
  rejected (by simp [Host,build])

theorem missing :
    ¬Batch calls [[[-1]],[[4,2],[-1,0]]] [[1]] :=
  lengthMismatch (by decide)

theorem trailing :
    ¬Batch calls [[[-1]]] [[1],[0,1]] :=
  lengthMismatch (by decide)

theorem wrongOutcome (no : ∀ c w n, ¬calls c w n (.ok (.returned (.bool true))))
    {b : Bytes} {read : Bytes → Option Cert} {e : Expected} {prepared : Prepared} :
    ¬Verified calls read e b prepared := by
  intro ok
  obtain ⟨cert,_,_,ms,_,_,_,_,_,_,_,_,_,nonempty,batch⟩ := received ok
  generalize cert.weights = weights at batch
  cases batch with
  | nil => exact nonempty rfl
  | @cons m _ ws _ head _ =>
    cases made : build m ws with
    | reject | limit => simp [Host,made] at head
    | invoke c w n => exact no _ _ _ ((exactCall made).mp head)

theorem falseVerdict {b : Bytes} {read : Bytes → Option Cert} {e : Expected} {prep : Prepared} :
    ¬Verified (fun _ _ _ r => r = .ok (.returned (.bool false))) read e b prep :=
  wrongOutcome (by simp)

theorem errorVerdict {b : Bytes} {read : Bytes → Option Cert} {e : Expected} {prep : Prepared} :
    ¬Verified (fun _ _ _ r => r = .error ()) read e b prep :=
  wrongOutcome (by simp)

run_cmd do
  checkNativeProofAxioms ``twoCalls
  checkNativeProofAxioms ``swapped
  checkNativeProofAxioms ``wrongOutcome

end Makoto.S1.ScalarHost
