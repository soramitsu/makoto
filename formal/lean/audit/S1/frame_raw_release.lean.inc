import FrameRawPinned
import FrameRawPackage
import FrameRawProjection

/-! End-to-end replay for original direct scalar packages. No host call
    relation or interpreter correctness hypothesis is an input to run.
    The success condition can also be compared to any separate verifier
    on exactly the generated requests. -/

namespace Makoto.S1.ScalarHost.Execution
open NativeProof RuntimeRefinement RuntimeTrace Frames.Observed Frames.Raw.Pinned EvidenceReplay
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def run (route : Route) (prelude : Bytes) (x : Package) : Option (List Observation) := do
  let qs ← prepare route prelude x
  qs.mapM (execute actualTyped typed8)

variable {route : Route} {prelude : Bytes} {x : Package}
    {host : RuntimeRefinement.Calls} {rs other : List Observation} {qs : List Request}

theorem trace : run route prelude x = some rs ↔
    ∃ requests, prepare route prelude x = some requests ∧ Each (Exact actualTyped typed8) requests rs := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,ordered]

theorem count (ready : prepare route prelude x = some qs) (ok : run route prelude x = some rs) :
    qs.length = rs.length := by
  obtain ⟨_,seen,log⟩ := trace.mp ok
  cases Option.some.inj (ready.symm.trans seen)
  exact Each.length log

theorem unchanged (ok : run route prelude x = some rs) (different : other ≠ rs) :
    run route prelude x ≠ some other :=
  fun changed => different (Option.some.inj (changed.symm.trans ok))

theorem derived (ok : run route prelude x = some rs) :
    Released route (calls rs) prelude x ∧ Frames.Storage.covered actualTyped typed8 (calls rs) := by
  obtain ⟨qs,ready,log⟩ := trace.mp ok
  exact ⟨release.mpr ⟨qs,ready,observed log⟩,acceptance.mp (checked log)⟩

def source (ok : run route prelude x = some rs) : Source (calls rs) :=
  ⟨actualTyped,8,5,6,7,typed8,rfl,abi8,
    by rw [programErasure]; rfl, by rw [programErasure]; rfl,
    by rw [programErasure]; rfl, by rw [programErasure]; rfl,(derived ok).2⟩

/-- The exact additional obligation for a separately accepted package.
    Off-path invocations and all rejected inputs are irrelevant. -/
theorem required (ok : Released route host prelude x) :
    (∃ records, run route prelude x = some records) ↔
    ∀ requests, prepare route prelude x = some requests → Agrees actualTyped typed8 host requests := by
  constructor
  · rintro ⟨records,result⟩ requests ready q mem c w n sent _
    obtain ⟨_,planned,log⟩ := trace.mp result
    cases Option.some.inj (ready.symm.trans planned)
    have yes := observed log q mem
    simp only [Host,sent] at yes
    obtain ⟨out,called,response⟩ := yes
    cases (accepting out).mp response.symm
    exact Frames.Raw.Pinned.replay.mp (checked log) c w n ⟨_,_,sent⟩ called
  · intro agree
    obtain ⟨requests,ready,seen⟩ := release.mp ok
    obtain ⟨records,result⟩ := Execution.replay seen (agree _ ready)
    exact ⟨records,trace.mpr ⟨_,ready,ordered.mp result⟩⟩

theorem exactness :
    (∃ records, run route prelude x = some records) ↔
    ∃ host, Released route host prelude x ∧ Frames.Storage.covered actualTyped typed8 host := by
  constructor
  · rintro ⟨records,result⟩
    exact ⟨calls records,derived result⟩
  · rintro ⟨host,ok,law⟩
    exact (required ok).mpr fun _ _ =>
      localize (Frames.Raw.Pinned.replay.mp (acceptance.mpr law))

/-- The execution has the same ordered inputs, Boolean results and
    statement counters at the typed interpreter's default limits. -/
def Reported (q : Request) (r : Observation) : Prop :=
  HostMatrixSource.build q.1 q.2 = .invoke r.cells r.weights r.columns ∧
  r.answer = true ∧ RuntimeVerdict.defaultCheck actualTyped 8 q.1 q.2 = some r.answer ∧
  ∃ report, RuntimeMachine.invoke actualTyped (2*RuntimeEntry.maxSteps+1)
      RuntimeEntry.maxDepth RuntimeEntry.maxSteps 8 (Frames.params r.cells r.weights r.columns)
      none = some report ∧ report.verdict = r.answer ∧ report.steps = r.ticks

theorem reports (ok : run route prelude x = some rs) :
    ∃ requests, prepare route prelude x = some requests ∧ Each Reported requests rs := by
  obtain ⟨requests,ready,log⟩ := trace.mp ok
  refine ⟨_,ready,?_⟩
  clear ok ready
  induction log with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons ⟨h.1,h.2.2,Frames.Raw.observedReport
      (id := 8) (aid := 5) (pid := 6) (gid := 7)
      table rfl abi8 (by rw [programErasure]; rfl) h.1 h.2.1⟩ ih

/-- The same release criterion can be stated entirely on projected
    values. Histories for slot tags can be reconstructed. -/
theorem projected :
    (∃ records, run route prelude x = some records) ↔
    ∃ host, Released route host prelude x ∧ Frames.Cursor.agrees actualTyped typed8 host := by
  simp only [exactness,Frames.Storage.equivalence]

theorem correct (ok : run route prelude x = some rs) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p → route.correct p :=
  total (source ok) (derived ok).1

theorem entryCorrect (ok : run entry prelude x = some rs) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p → Entry.Correct p :=
  correct ok

theorem structuredCorrect (ok : run structured prelude x = some rs) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p →
      Structured.Complete p (Mixed.ranks p) ∧ Structured.Verified p :=
  correct ok

run_cmd do
  checkNativeProofAxioms ``trace
  checkNativeProofAxioms ``derived
  checkNativeProofAxioms ``required
  checkNativeProofAxioms ``exactness
  checkNativeProofAxioms ``reports
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``correct
  checkNativeProofAxioms ``entryCorrect
  checkNativeProofAxioms ``structuredCorrect

end Makoto.S1.ScalarHost.Execution
