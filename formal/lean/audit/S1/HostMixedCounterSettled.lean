import HostMixedCounterClock

/-! Remove the last forced option decision. Both cells are still in
    the registry. Only a grant needs the remaining listener schedule. -/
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

def afterGrant (p : Schema.Program) (req : HostBox.Request emptyObs)
    (a : Mutex.Start) (t : Mutex.Table) (body : Raw.Block) :=
  (finish p req a t).resume 1 10 (readyAt body (a.ctrl.ticks+2) (output p req a))

theorem settled (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps)
    (wide : 3 ≤ slice) (b : Raw.Budget) (o : Heap.Oracle) :
    let a := start p req r x q addr y j
    let t := before p req r x q addr y j
    let m := machine p b o (serving p service level minimum slice worker mode)
    Offset.Alone.Safe m (.running (finish p req a t)) ↔
      (req.oracle (req.next+1) = true →
        Offset.Alone.Safe m (.running (afterGrant p req a t (code r x q)))) := by
  intro a t m
  obtain ⟨only,_,two,_⟩ := base mk (by omega) m
  have step := scheduled (service := service) (minimum := minimum) (worker := worker)
    (mode := mode) (level := level) h shape filled mk which time wide b o
  refine (Offset.Alone.reduce (m := m) (single only two p req) 1).trans ?_
  rw [Offset.Alone.run]
  split at step
  next yes =>
    rw [step,imp_iff_right yes]
    rfl
  next no =>
    rw [step]
    exact ⟨fun _ grant => False.elim (no grant),fun _ => Offset.Alone.exitSafe⟩

theorem both (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps)
    (wide : 3 ≤ slice) :
    let a := start p req r x q addr y j
    let t := before p req r x q addr y j
    let m := machine p req.budget req.oracle (serving p service level minimum slice worker mode)
    Offset.Alone.Safe m (.running t) ↔
      (req.oracle (req.next+1) = true →
        Offset.Alone.Safe m (.running (afterGrant p req a t (code r x q)))) := by
  intro a t m
  have funded : a.ctrl.ticks+1 < req.budget.steps := time
  have first : a.ctrl.ticks < req.budget.steps := by omega
  refine (advance h shape mk which (serving p service level minimum slice worker mode)).trans ?_
  rw [resume,if_pos first,if_pos funded]
  exact settled h shape filled mk which time wide req.budget req.oracle

#print axioms settled
#print axioms both
end Reader.Limit.Decision.FirstWrap.Counter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
