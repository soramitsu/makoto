import HostMixedCounterSwitch
import HostMixedWrapService

/-! The installed scheduler selects the atomic decision on the actual
    table. The budget and oracle issuing a counter need not coincide
    with those installed for the remaining service. -/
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

theorem single {a : Mutex.Start} {t : Mutex.Table}
    (only : Only t a) (two : t.cells.next = 2) (p : Schema.Program)
    (req : HostBox.Request emptyObs) :
    Only (finish p req a t) (output p req a) := by
  unfold finish Constructor.second
  rw [two]
  exact (only.resume _).resume _

theorem scheduled (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps)
    (wide : 3 ≤ slice) (b : Raw.Budget) (o : Heap.Oracle) :
    let a := start p req r x q addr y j
    let m := machine p b o (serving p service level minimum slice worker mode)
    let u := output p req a
    let n := (position r x q y).ticks+2+3+2
    m.dispatch u = if req.oracle (req.next+1) then
      .next (readyAt (code r x q) n u) else .ret (number 2 .U8) := by
  intro a m u n
  have fit := (occupied h shape filled mk which).1
  have scan := (sites h shape.options).2.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,answer,_,_,pos⟩ := completed h shape mk which time m
  have slots : OptionStep.Present u .atomic := by
    change (u.aux 14).isSome = true
    rw [answer]
    rfl
  have branch := switched (b := ⟨n+3,b.depth⟩) h shape filled mk which time (Nat.le_refl _) m
  split
  next yes =>
    rw [if_pos yes] at branch
    exact OptionStep.scheduled (mode := mode) fit pos scan slots wide branch.1 (Nat.le_refl _)
      b o service minimum level worker
  next no =>
    rw [if_neg no] at branch
    obtain ⟨z,ran,_,cost,_⟩ := branch
    exact OptionStep.scheduled (mode := mode) fit pos scan slots wide ran (Nat.le_of_eq cost)
      b o service minimum level worker

#print axioms single
#print axioms scheduled
end Reader.Limit.Decision.FirstWrap.Counter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
