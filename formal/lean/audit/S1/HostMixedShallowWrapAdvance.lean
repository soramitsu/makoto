import HostMixedShallowWrapPair

/-! Remove the second forced scheduler step when its tick is funded.
    The residual state stays at the registered table when it is not.
    Nothing here consumes the published option. -/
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

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

namespace Wrap
open Offset.Alone
variable {a₀ : Node obs}

theorem advance (h : Context p (tall req) r x q addr cap)
    (ok : FirstWrap.checked p = true) (id : req.fid = 10)
    (two : req.budget.depth = 2) (filled : Filled p r x y)
    (mk : make p req.budget (startNode req r x q addr y) = some j) (d : Driver obs) :
    let a := startNode req r x q addr y
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running (table p req.budget a j)) ↔
      Offset.Alone.Safe m (.running (FirstWrap.resume p req a j)) := by
  dsimp only
  unfold FirstWrap.resume
  split
  next paid =>
    have wrapped := packed h ok two filled mk paid
    exact (after id mk d).symm.trans (FirstWrap.paid id mk wrapped d)
  exact Iff.rfl

def jobs (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs) : Prop :=
  ∀ r, Ran p (tall req) r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p (tall req) r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps → permits p req r x q y = true →
        ∀ j, make p req.budget (startNode req r x q addr y) = some j →
          Offset.Alone.Safe (machine p req.budget req.oracle d)
            (.running (FirstWrap.resume p req (startNode req r x q addr y) j))

theorem jobsIff (ok : FirstWrap.checked p = true) (id : req.fid = 10)
    (two : req.budget.depth = 2) (d : Driver obs) :
    Shallow.jobs p req d ↔ jobs p req d := by
  constructor
  · intro safe r run x parsed q addr cap h yes y filled fuel time frames j mk
    exact (advance h ok id two filled mk d).mp
      (safe r run x parsed q addr cap h yes y filled fuel time frames j mk)
  intro safe r run x parsed q addr cap h yes y filled fuel time frames j mk
  exact (advance h ok id two filled mk d).mpr
    (safe r run x parsed q addr cap h yes y filled fuel time frames j mk)

def tasks (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs) : Prop :=
  if req.budget.depth = 2 then jobs p req d
  else ∀ r, Ran p req r → ∀ x, Parsed p r x → FirstWrap.jobs p req d r x

theorem tasksIff (ok : FirstWrap.checked p = true) (id : req.fid = 10) (d : Driver obs) :
    Shallow.tasks p req d ↔ tasks p req d := by
  unfold Shallow.tasks tasks
  split
  · rename_i two
    exact jobsIff ok id two d
  exact ⟨fun safe _ run _ parsed => (FirstWrap.jobsIff ok id d).mp (safe _ run _ parsed),
    fun safe _ run _ parsed => (FirstWrap.jobsIff ok id d).mpr (safe _ run _ parsed)⟩

#print axioms advance
#print axioms jobsIff
#print axioms tasksIff
end Wrap
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
