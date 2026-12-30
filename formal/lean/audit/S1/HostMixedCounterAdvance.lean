import HostMixedCounterIssued

/-! Charge each counter action separately. Retain the incoming duty
    at offset thirteen if its turn is unfunded, and the registered
    table at offset fourteen if only the constructor can run. -/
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

namespace FirstWrap.Counter
open Offset.Alone
variable {j : Constructor.Request} {d₀ : Driver obs} {w : Schema.Func} {v₀ : Node obs}

variable {pool : Pool obs}

def resume (p : Schema.Program) (req : HostBox.Request obs) (a : Node obs) (t : Pool obs) :=
  if a.ctrl.ticks < req.budget.steps then
    if a.ctrl.ticks+1 < req.budget.steps then finish p req a t
    else between p req a t
  else t

theorem firstTurn (only : Only pool v₀)
    (mk : make p req.budget v₀ = some (request v₀)) (d : Driver obs) :
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running pool) ↔
      Offset.Alone.Safe m (.running (between p req v₀ pool)) := by
  let m := machine p req.budget req.oracle d
  have first : m.dispatch v₀ = .newCell (request v₀).cell
      (registered p req.budget v₀ (request v₀)) := by
    simp [m,machine,driver,mk]
  refine (Offset.Alone.reduce (m := m) only 1).trans ?_
  rw [Offset.Alone.run,first]
  rfl

theorem bothTurns (only : Only pool v₀)
    (mk : make p req.budget v₀ = some (request v₀))
    (wrap : wrapper p req.budget (registered p req.budget v₀ (request v₀) pool.cells.next) =
      some Constructor.Echo.word) (d : Driver obs) :
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running pool) ↔
      Offset.Alone.Safe m (.running (finish p req v₀ pool)) := by
  let m := machine p req.budget req.oracle d
  let v := registered p req.budget v₀ (request v₀) pool.cells.next
  have first : m.dispatch v₀ = .newCell (request v₀).cell
      (registered p req.budget v₀ (request v₀)) := by
    simp [m,machine,driver,mk]
  have second : m.dispatch v = .next (Constructor.result p req.budget v
      Constructor.Echo.word req.oracle) := by
    simp [m,machine,driver,v,exclusive (Constructor.verified wrap),Constructor.fallback,wrap]
  refine (Offset.Alone.reduce (m := m) only 2).trans ?_
  rw [Offset.Alone.run,first]
  change Offset.Alone.Duties m (Offset.Alone.run m 1 (between p req v₀ pool) v) ↔ _
  rw [Offset.Alone.run,second]
  rfl

theorem advance (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction) (d : Driver obs) :
    let a := start p req r x q addr y j
    let t := before p req r x q addr y j
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running t) ↔ Offset.Alone.Safe m (.running (resume p req a t)) := by
  dsimp only
  unfold resume
  split
  next funded =>
    change (position r x q y).ticks+2+3 < req.budget.steps at funded
    obtain ⟨only,_,idx,_⟩ := base mk (by omega) d
    have ctor := construct h shape mk which funded
    split
    next again =>
      have wrap := packed h shape mk which again
      rw [← idx] at wrap
      exact bothTurns only ctor wrap d
    exact firstTurn only ctor d
  exact Iff.rfl

#print axioms firstTurn
#print axioms bothTurns
#print axioms advance
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
