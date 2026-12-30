import HostMixedCounterSettled
import HostMixedCounterRenewReady

/-! With a paid first wrapper the only possible remaining schedule
    begins at the next source statement after two grants. If the
    counter needs renewal its answer comes from the service oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {mode : OptionStep.Mode} {p : Schema.Program}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}

    {minimum slice level : Nat} {worker : Raw.Budget} {service : HostBox.Request emptyObs}
    {g w : Schema.Func} {b : Raw.Budget} {o : Heap.Oracle}

def suffix (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (d : Mutex.Machine) (r : Sample emptyObs) (x : Second emptyObs) (q : Plan)
    (addr : Int) (y : Trial emptyObs) (j : Constructor.Request) : Prop :=
  let z := Renew.reference req service r x q y
  let a := start p z r x q addr y j
  let t := before p z r x q addr y j
  let m := machine p req.budget req.oracle d
  req.oracle req.next = true →
    (if (position r x q y).ticks+6 < req.budget.steps
     then req.oracle (req.next+1) else service.oracle (req.next+1)) = true →
      Offset.Alone.Safe m (.running (afterGrant p z a t (code r x q)))

theorem twice (h : Context p req r x q addr cap) (ok : checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (room : (position r x q y).ticks+1 < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let d := serving p service level minimum slice worker mode
    Runtime p req d (.handoff (node req r x q addr y)) ↔
      suffix p req service d r x q addr y j := by
  intro d
  obtain ⟨_,_,shape⟩ := layoutOK h ok
  obtain ⟨_,seen,which,_⟩ := Decision.made h
    (FirstWrap.shape h (sites h shape.options).1).1 filled (by omega)
  rw [Option.some.inj (seen.symm.trans mk)] at which
  refine (Renew.scheduled (service := service) (minimum := minimum) (mode := mode) (level := level)
    (worker := worker) h ok id filled room mk wide depth).trans ?_
  apply forall_congr'
  intro _
  let n := (position r x q y).ticks
  have bothClocks := settled (minimum := minimum) (worker := worker) (mode := mode) (level := level)
    (service := service) (Renew.context h service n) shape filled (Renew.sameFirst mk room service n).1
    which (Renew.clock req service n) wide req.budget req.oracle
  rw [show (Renew.funded req service n).next = req.next from rfl,Renew.secondBit] at bothClocks
  exact bothClocks

#print axioms twice
end Reader.Limit.Decision.FirstWrap.Counter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
