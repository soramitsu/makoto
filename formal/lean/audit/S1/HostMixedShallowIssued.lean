import HostMixedShallowMutex

/-! With both caller clocks funded, a positive descriptor on the
    smaller stack leaves the job after issuing the very same mutex
    exactly when no reference step used its final frame. -/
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

def permits (p : Schema.Program) (req : HostBox.Request obs) (r : Sample obs)
    (x : Second obs) (q : Plan) (y : Trial obs) :=
  fits p r.parent (ample req (position r x q y)) req.oracle (Limit.cost r x+cost y)
    (beginAt r) (boot req r)

theorem issue (h : Context p (tall req) r x q addr cap) (ok : checked p = true)
    (two : req.budget.depth = 2) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps) (d : Driver obs) :
    let a := startNode req r x q addr y
    ∃ j, make p req.budget a = some j ∧ j.atSite = instruction ∧
      j.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
      Issued p req.budget (machine p req.budget req.oracle d) (Offset.Alone.freshTable a)
        1 10 a j (table p req.budget a j) ∧
      (registered p req.budget a j 1).aux 8 = some (SharedCells.raw (ticket j 1)) ∧
      (store (registered p req.budget a j 1)).locals[8]? = some empty ∧
      j.rest.locals[7]? = some empty := by
  obtain ⟨j,mk,site,cell⟩ := existsRequest h ok two filled time
  let a := startNode req r x q addr y
  have apart : Separate a := by simp [Separate,a,startNode]
  have valid : Registry p (Offset.Alone.freshTable a) := Tasks.Table.valid_empty _
  have fired := issued (Offset.Alone.alone a).1 valid apart mk
    (Constructor.fallback p req.budget req.oracle d)
  have slots := fired.checked.atSlot 1
  have moved := fired.checked.consumed 7 (by rw [site]; rfl)
  rw [site] at slots
  exact ⟨j,mk,site,cell,fired,slots.1,slots.2.1,moved.2⟩

theorem positive (source : echo bs = some p) (ok : checked p = true)
    (id : req.fid = 10) (args : req.args = []) (two : req.budget.depth = 2)
    (h : Context p (tall req) r x q addr cap) (yes : 0 ≤ descriptor x addr)
    (filled : Filled p r x y) (d : Driver obs) :
    Runtime p req d (Dispatch.read bs req) ↔
      (Limit.cost r x + cost y < req.fuel → (position r x q y).ticks < req.budget.steps →
        permits p req r x q y = true →
        ∀ j, make p req.budget (startNode req r x q addr y) = some j →
          Offset.Alone.Safe (machine p req.budget req.oracle d)
            (.running (table p req.budget (startNode req r x q addr y) j))) := by
  have path := arrived h (required (facts ok).1).1 yes filled
  have full := joined h id rfl path
  rw [entry source ok id args two h.first full late d]
  apply forall_congr'
  intro enough
  apply forall_congr'
  intro time
  apply forall_congr'
  intro _
  cases count : req.fuel-(Limit.cost r x+cost y) with
  | zero => omega
  | succ k =>
    rw [handoff h ok two filled time]
    constructor
    · exact fun safe _ mk => (after id mk d).mp safe
    intro safe
    obtain ⟨j,mk,_⟩ := issue h ok two filled time d
    exact (after id mk d).mpr (safe j mk)

#print axioms issue
#print axioms positive
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
