import HostMixedListenIssued

/-! Reduce the parent requirement at the listener to the scheduler
    job after the first mutex. Both reader executions and the
    zeroed Stats execution exist for every admissible input tape.
    The only clocks in the job are the original parent clocks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

theorem required (ok : verified p = true) :
    statsChecks p = true ∧ checks p = true ∧ Limit.ready p = true := by
  have stats := (Bool.and_eq_true_iff.mp ok).1
  refine ⟨stats,?_⟩
  simp only [statsChecks,Bool.and_eq_true] at stats
  have basic := stats.1.1.1.1
  refine ⟨basic,?_⟩
  simp only [checks,Bool.and_eq_true] at basic
  exact basic.1.1.1.1

def jobs (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs)
    (r : Sample obs) (x : Second obs) : Prop :=
  ∀ q addr cap, Context p req r x q addr cap → 0 ≤ descriptor x addr →
    ∀ y, Filled p r x y → Limit.cost r x + cost y < req.fuel →
      (position r x q y).ticks < req.budget.steps →
      ∀ j, make p req.budget (node req r x q addr y) = some j →
        Offset.Alone.Safe (machine p req.budget req.oracle d)
          (.running (table p req.budget (node req r x q addr y) j))

theorem reduced (source : echo bs = some p) (ok : verified p = true)
    (id : req.fid = 10) (h : Ran p req r) (ran : Parsed p r x) (d : Driver obs) :
    Limit.remaining p req d r x ↔ jobs p req d r x := by
  constructor
  · intro safe q addr cap ctx yes y filled fuel time j mk
    apply (after id mk d).mp
    have before : (listener r x).ticks < req.budget.steps := by
      change (listener r x).ticks+4+1+y.out.state.ticks < req.budget.steps at time
      omega
    exact (positive ctx ok yes filled _ d).mp (safe (by omega) before) (by omega) time
  intro safe _ _
  obtain ⟨guarded,basic,_⟩ := required ok
  obtain ⟨q,addr,cap,ctx⟩ := witnesses h ran basic
  by_cases no : descriptor x addr < 0
  · exact exit ctx no d _
  have yes : 0 ≤ descriptor x addr := by omega
  obtain ⟨_,seen,_⟩ := Transcript.checked source
  obtain ⟨_,_,_,⟨model,_⟩,_⟩ := HostReserve.VC.Package.Echo.inspected seen
  letI : Meaning := model
  obtain ⟨y,filled⟩ := construct h x guarded
  apply (positive ctx ok yes filled _ d).mpr
  intro fuel time
  obtain ⟨j,mk,_⟩ := issue ctx ok filled time d
  exact (after id mk d).mpr (safe q addr cap ctx yes y filled (by omega) time j mk)

theorem deep (source : echo bs = some p) (ok : verified p = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 3 ≤ req.budget.depth)
    (d : Driver obs) :
    Runtime p req d (Dispatch.read bs req) ↔
      ∀ r, Ran p req r → ∀ x, Parsed p r x → jobs p req d r x := by
  have test := (Bool.and_eq_true_iff.mp (required ok).2.2).1
  rw [both source test id args depth]
  exact ⟨fun safe r h x parsed => (reduced source ok id h parsed d).mp (safe r h x parsed),
    fun safe r h x parsed => (reduced source ok id h parsed d).mpr (safe r h x parsed)⟩

#print axioms required
#print axioms reduced
#print axioms deep
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
