import FrameReceiptCoverage
import FrameRawRelease

/-! Replay the external callback arguments directly through the pinned
    driver. The package theorem follows without any assumption about
    an external decoder, syntax tree, matrix representation or host
    answer. The source of a purported trace is outside this theorem. -/

namespace Makoto.S1.ScalarHost.Intake
open NativeProof RuntimeRefinement HostMatrixSource EvidenceReplay EvidenceSource
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open Frames.Raw.Pinned Frames.Observed

def invoke : Dispatch → Option Observation
  | .invoke c w n => do
    let (ticks,yes) ← Frames.Raw.verdict actualTyped Frames.Cursor.budget
      (Frames.Storage.start typed8 (Frames.params c w n))
    guard yes
    return ⟨c,w,n,ticks,true⟩
  | _ => none

def replay (route : Route) (prelude : Bytes) (x : Package) (os : List Record) :
    Option (List Observation) := do
  compare route prelude x os
  (arguments os).mapM invoke

variable {route : Route} {prelude : Bytes} {x : Package}
    {os other : List Record} {rs rest : List Observation}

theorem equivalent (ok : compare route prelude x os = some ()) :
    replay route prelude x os = Execution.run route prelude x := by
  obtain ⟨qs,ready,same⟩ := callbacks invoke ok
  simp only [replay,ok,Execution.run,ready,Option.bind_eq_bind,Option.bind_some,← same]
  rfl

theorem original (ok : replay route prelude x os = some rs) :
    compare route prelude x os = some () ∧ Execution.run route prelude x = some rs := by
  cases checked : compare route prelude x os with
  | none => simp [replay,checked] at ok
  | some u =>
    cases u
    exact ⟨rfl,(equivalent checked).symm.trans ok⟩

theorem deterministic (a : replay route prelude x os = some rs)
    (b : replay route prelude x other = some rest) : os = other ∧ rs = rest :=
  ⟨exactInput (original a).1 (original b).1,Option.some.inj ((original a).2.symm.trans (original b).2)⟩

theorem reports (ok : replay route prelude x os = some rs) :
    ∃ qs, Execution.prepare route prelude x = some qs ∧ qs.map issued = arguments os ∧
      Each Execution.Reported qs rs := by
  obtain ⟨seen,ran⟩ := original ok
  obtain ⟨_,ready,same⟩ := complete seen
  obtain ⟨qs,prepared,all⟩ := Execution.reports ran
  cases Option.some.inj (ready.symm.trans prepared)
  exact ⟨_,ready,same,all⟩

theorem correct (ok : replay route prelude x os = some rs) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p → route.correct p :=
  Execution.correct (original ok).2

theorem realization : Execution.run route prelude x = some rs ↔
    ∃ os, replay route prelude x os = some rs ∧
      ∀ other, compare route prelude x other = some () → other = os := by
  constructor
  · intro ran
    obtain ⟨os,ok,_⟩ := hostRelease.mp (Execution.derived ran).1
    exact ⟨os,(equivalent ok).trans ran,fun _ checked => exactInput checked ok⟩
  · rintro ⟨_,accepted,_⟩
    exact (original accepted).2

run_cmd do
  checkNativeProofAxioms ``equivalent
  checkNativeProofAxioms ``deterministic
  checkNativeProofAxioms ``reports
  checkNativeProofAxioms ``correct
  checkNativeProofAxioms ``realization

end Makoto.S1.ScalarHost.Intake
