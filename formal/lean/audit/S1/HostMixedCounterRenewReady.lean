import HostMixedCounterRenewTurns

/-! The grant branch at the mutex leaves exactly the table after
    both counter operations, even when the caller clock ends before
    registration. The original mixed driver still runs the suffix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {mode : OptionStep.Mode} {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

theorem beforeEq (mk : make p req.budget (node req r x q addr y) = some j)
    (room : (position r x q y).ticks+1 < req.budget.steps) (service : HostBox.Request emptyObs) :
    before p (reference req service r x q y) r x q addr y j = before p req r x q addr y j := by
  let z := reference req service r x q y
  have same : node z r x q addr y = node req r x q addr y := rfl
  obtain ⟨_,published,table⟩ := sameFirst mk room service (position r x q y).ticks
  change before p z r x q addr y j = _
  unfold before start
  rw [same]
  dsimp only [z,reference]
  rw [table,published]

theorem scheduled (h : Context p req r x q addr cap) (ok : Counter.checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (room : (position r x q y).ticks+1 < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let z := reference req service r x q y
    let a := start p z r x q addr y j
    let t := before p z r x q addr y j
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    Runtime p req d (.handoff (node req r x q addr y)) ↔
      (req.oracle req.next = true → Offset.Alone.Safe m (.running (finish p z a t))) := by
  intro z a t d m
  obtain ⟨_,_,shape⟩ := layoutOK h ok
  have previous := FirstWrap.scheduled (service := service) (mode := mode) (level := level)
    (minimum := minimum) (worker := worker) h shape.options id filled room mk wide
  obtain ⟨_,seen,which,_⟩ := Decision.made h
    (FirstWrap.shape h (sites h shape.options).1).1 filled (by omega)
  have key := Option.some.inj (seen.symm.trans mk)
  rw [key] at which
  have step : Offset.Alone.Safe m (.running t) ↔
      Offset.Alone.Safe m (.running (finish p z a t)) :=
    turns h shape mk which room (by omega) depth
  apply previous.trans
  apply forall_congr'
  intro _
  refine Iff.trans ?_ step
  change Offset.Alone.Safe m (.running (before p req r x q addr y j)) ↔
    Offset.Alone.Safe m (.running (before p z r x q addr y j))
  rw [beforeEq mk room service]

#print axioms beforeEq
#print axioms scheduled
end Reader.Limit.Decision.FirstWrap.Counter.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
