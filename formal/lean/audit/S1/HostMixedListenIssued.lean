import HostMixedListenHandoff
import HostMixedSoloRun

/-! The single runnable entry task must allocate the first mutex.
    The new cell has identifier one. Its handle goes to the separate
    shared slot eight, leaving the ordinary slot empty. The wrapper
    allocation and the later schedule are still to be checked. -/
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

open Offset.Alone
variable {j : Constructor.Request} {v₀ : Node obs}

def table (p : Schema.Program) (b : Raw.Budget) (v : Node obs) (j : Constructor.Request) :=
  update p b v j (freshTable v) 1 10

theorem issue (h : Context p req r x q addr cap) (ok : verified p = true)
    (filled : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps)
    (d : Driver obs) :
    let a := node req r x q addr y
    ∃ j, make p req.budget a = some j ∧ j.atSite = instruction ∧
      j.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
      Issued p req.budget (machine p req.budget req.oracle d) (freshTable a) 1 10 a j
        (table p req.budget a j) ∧
      (registered p req.budget a j 1).aux 8 = some (SharedCells.raw (ticket j 1)) ∧
      (store (registered p req.budget a j 1)).locals[8]? = some empty ∧
      j.rest.locals[7]? = some empty := by
  obtain ⟨j,mk,site,cell⟩ := made h ok filled time
  let a := node req r x q addr y
  have apart : Separate a := by simp [Separate,a,node]
  have valid : Registry p (freshTable a) := Tasks.Table.valid_empty _
  have fired := issued (alone a).1 valid apart mk (Constructor.fallback p req.budget req.oracle d)
  have slots := fired.checked.atSlot 1
  have moved := fired.checked.consumed 7 (by rw [site]; rfl)
  rw [site] at slots
  exact ⟨j,mk,site,cell,fired,slots.1,slots.2.1,moved.2⟩

theorem after (id : req.fid = 10) (mk : make p req.budget v₀ = some j) (d : Driver obs) :
    Runtime p req d (.handoff v₀) ↔
      Offset.Alone.Safe (machine p req.budget req.oracle d) (.running (table p req.budget v₀ j)) := by
  let m := machine p req.budget req.oracle d
  have now : m.dispatch v₀ = .newCell j.cell (registered p req.budget v₀ j) := by
    simp [m,machine,driver,mk]
  refine (Offset.Alone.entry (p := p) (q := v₀) id d 1).trans ?_
  change Offset.Alone.Duties m (Offset.Alone.start m v₀ 1) ↔ _
  rw [Offset.Alone.start,Offset.Alone.run,now]
  rfl

#print axioms issue
#print axioms after
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
