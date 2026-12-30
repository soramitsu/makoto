import HostMixedWrapRenewStep

/-! The counter is reached later than the already exhausted caller
    clock. Its constructor and publication therefore use the service.
    The second bit is selected at the advanced cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {mode : OptionStep.Mode} {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

theorem turns (h : Context p req r x q addr cap) (shape : Counter.Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction) (time : (position r x q y).ticks < req.budget.steps)
    (short : req.budget.steps ≤ (position r x q y).ticks+1)
    (wide : 0 < slice) (depth : req.budget.depth = service.budget.depth) :
    let z := reference req service (position r x q y).ticks
    let a := Counter.start p z r x q addr y j
    let t := Counter.before p z r x q addr y j
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running t) ↔ Offset.Alone.Safe m (.running (Counter.finish p z a t)) := by
  intro z a t d m
  let v := registered p z.budget a (Counter.request a) 2
  have T : (position r x q y).ticks+2+3+1 < z.budget.steps :=
    clock req service (position r x q y).ticks
  have valid : Context p z r x q addr cap := context h _ _
  have seen : make p z.budget (node z r x q addr y) = some j := (funded mk time service).1
  obtain ⟨alone,_,idx,_⟩ := Counter.base seen (by omega) d
  have ctor : make p z.budget a = some (Counter.request a) :=
    Counter.construct valid shape seen which (by omega)
  have wrap : wrapper p z.budget v = some Constructor.Echo.word :=
    Counter.packed valid shape seen which T
  have first : m.dispatch a = .newCell (Counter.request a).cell
      (registered p z.budget a (Counter.request a)) :=
    Counter.Renew.issued ctor (Counter.Renew.initial shape) wide rfl depth
  have bit : Counter.Renew.policy req service v = z.oracle v.data.next := by
    have late : req.budget.steps ≤ v.ctrl.ticks := by
      obtain ⟨_,_,called,_⟩ := (Constructor.prepared ctor).source
      change req.budget.steps ≤ (Constructor.next p z.budget a).ticks
      rw [called.tick]
      change req.budget.steps ≤ (position r x q y).ticks+2+3+1
      omega
    rw [Counter.Renew.policy,if_neg (Nat.not_lt.mpr late)]
    exact (bits req service (position r x q y).ticks).2.symm
  have second : m.dispatch v = .next (Counter.output p z a) :=
    Counter.Renew.wrapped wrap (Counter.Renew.following shape (by omega) j) wide rfl depth bit
  refine (Offset.Alone.reduce (m := m) alone 2).trans ?_
  rw [Offset.Alone.run,first]
  change Offset.Alone.Duties m (Offset.Alone.run m 1 (Counter.between p z a t)
    (registered p z.budget a (Counter.request a) t.cells.next)) ↔ _
  change t.cells.next = 2 at idx
  rw [idx,Offset.Alone.run,second]
  unfold Counter.finish Constructor.second
  rw [idx]
  rfl

theorem scheduled (h : Context p req r x q addr cap) (ok : Counter.checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (short : req.budget.steps ≤ (position r x q y).ticks+1)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let z := reference req service (position r x q y).ticks
    let a := Counter.start p z r x q addr y j
    let t := Counter.before p z r x q addr y j
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    Runtime p req d (.handoff (node req r x q addr y)) ↔
      (z.oracle z.next = true → Offset.Alone.Safe m (.running (Counter.finish p z a t))) := by
  intro z a t d m
  obtain ⟨_,_,shape⟩ := Counter.layoutOK h ok
  have valid : Context p z r x q addr cap := context h _ _
  have seen : make p z.budget (node z r x q addr y) = some j := (funded mk time service).1
  have large : (position r x q y).ticks+2+3+1 < z.budget.steps :=
    clock req service (position r x q y).ticks
  have first := (after id mk d).trans
    (FirstWrap.advance h (sites h shape.options).1 id filled time mk d)
  have second := tableIff (service := service) (mode := mode) (level := level) (minimum := minimum)
    (worker := worker) h shape.options filled time short mk (by omega : 0 < slice) depth
  have third := optionIff (service := service) (mode := mode) (level := level) (minimum := minimum)
    (worker := worker) valid shape.options filled (by omega) seen wide req.budget req.oracle
  apply ((first.trans second).trans third).trans
  apply forall_congr'
  intro _
  have which := (slot h shape.options filled time mk).1
  exact turns h shape mk which time short (by omega) depth

#print axioms turns
#print axioms scheduled
end Reader.Limit.Decision.FirstWrap.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
