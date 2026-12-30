import HostMixedShallowExit

/-! The parent has no suspended frames at the first mutex. The same
    instruction and cell request are valid at both depths. Preserve
    the smaller room field on the node given to the scheduler. -/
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

def startNode (req : HostBox.Request obs) (r : Sample obs) (x : Second obs)
    (q : Plan) (addr : Int) (y : Trial obs) : Node obs :=
  ⟨position r x q y,lower (Decision.reached (tall req) r x addr y),fun _ => none⟩

theorem same (two : req.budget.depth = 2) :
    make p req.budget (startNode req r x q addr y) =
      make p (tall req).budget (node (tall req) r x q addr y) := by
  have equiv : ∀ j, caller p req.budget (startNode req r x q addr y) j =
      caller p (tall req).budget (node (tall req) r x q addr y) j := by
    intro j
    have small : (startNode req r x q addr y).ctrl.saved.length < req.budget.depth := by
      change 0 < req.budget.depth
      omega
    have high : (node (tall req) r x q addr y).ctrl.saved.length < (tall req).budget.depth :=
      Nat.zero_lt_succ _
    simp only [caller,small,high,decide_true]
    rfl
  simp only [make,equiv]
  rfl

theorem existsRequest (h : Context p (tall req) r x q addr cap)
    (ok : checked p = true) (two : req.budget.depth = 2)
    (filled : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps) :
    ∃ j, make p req.budget (startNode req r x q addr y) = some j ∧
      j.atSite = instruction ∧ j.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ := by
  rw [same two]
  exact made h (facts ok).1 filled time

theorem handoff (h : Context p (tall req) r x q addr cap)
    (ok : checked p = true) (two : req.budget.depth = 2)
    (filled : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps) (n : Nat) :
    Dispatch.eval p r.parent req.budget req.oracle (n+1) (position r x q y)
      (lower (Decision.reached (tall req) r x addr y)) = .handoff (startNode req r x q addr y) := by
  obtain ⟨j,mk,_⟩ := existsRequest h ok two filled time
  have free : spent Raw.machine req.budget (position r x q y) = false := by
    change (true && decide (req.budget.steps ≤ (position r x q y).ticks)) = false
    simp [Nat.not_le.mpr time]
  have boundary : Entry.boundary p req.budget (position r x q y)
      (lower (Decision.reached (tall req) r x addr y)) = some (startNode req r x q addr y) := by
    change (do let _ ← make p req.budget (startNode req r x q addr y)
               return startNode req r x q addr y) = _
    rw [mk]
    rfl
  have pos : room (Decision.reached (tall req) r x addr y) ≠ 0 := Nat.succ_ne_zero _
  have stop : effectAt Raw.machine (engine obs req.oracle) p r.parent
      (lower (Decision.reached (tall req) r x addr y)) (position r x q y).live.stack =
      .error .invalid := by
    rw [effect h.plain,increase pos]
    have high : effectAt Raw.machine (engine obs req.oracle) p r.parent
        (Decision.reached (tall req) r x addr y) (position r x q y).live.stack =
        .error .invalid := stopped h (facts ok).1 y
    rw [high]
    rfl
  simp only [Dispatch.eval,free,Bool.false_eq_true,if_false,stop,boundary,Dispatch.choose]

#print axioms same
#print axioms existsRequest
#print axioms handoff
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
