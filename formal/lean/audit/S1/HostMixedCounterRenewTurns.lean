import HostMixedCounterRenewStep

/-! The sole runnable task issues the counter at identifier two and
    then publishes at the next allocator cursor. Keep the original
    caller's machine for every transition out of the resulting table. -/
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

def reference (req service : HostBox.Request emptyObs) (r : Sample emptyObs)
    (x : Second emptyObs) (q : Plan) (y : Trial emptyObs) :=
  funded req service (position r x q y).ticks

theorem bit (shape : Layout p r x q g w)
    (service : HostBox.Request emptyObs) (y : Trial emptyObs) (j : Constructor.Request) :
    let z := reference req service r x q y
    let a := start p z r x q addr y j
    let v := registered p z.budget a (request a) 2
    policy req service v = z.oracle v.data.next := by
  intro z a v
  have time := clock req service (position r x q y).ticks
  have ctrl : v.ctrl = counterAt (code r x q) 14 ((position r x q y).ticks+2+3+1) :=
    advances (req := z) shape (Nat.lt_trans (Nat.lt_succ_self _) time) j
  have next : v.data.next = req.next+1 := rfl
  rw [policy,ctrl,next]
  exact (secondBit req service (position r x q y).ticks).symm

theorem turns (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction) (room : (position r x q y).ticks+1 < req.budget.steps)
    (wide : 0 < slice) (depth : req.budget.depth = service.budget.depth) :
    let z := reference req service r x q y
    let a := start p z r x q addr y j
    let t := before p z r x q addr y j
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running t) ↔ Offset.Alone.Safe m (.running (finish p z a t)) := by
  intro z a t d m
  let v := registered p z.budget a (request a) 2
  have T : (position r x q y).ticks+2+3+1 < z.budget.steps :=
    clock req service (position r x q y).ticks
  have valid : Context p z r x q addr cap := context h _ _
  have seen : make p z.budget (node z r x q addr y) = some j :=
    (sameFirst mk room service _).1
  obtain ⟨alone,_,idx,_⟩ := base seen (by omega) d
  have ctor : make p z.budget a = some (request a) :=
    construct valid shape seen which (by omega)
  have wrap : wrapper p z.budget v = some Constructor.Echo.word :=
    packed valid shape seen which T
  have first : m.dispatch a = .newCell (request a).cell (registered p z.budget a (request a)) :=
    issued ctor (initial shape) wide rfl depth
  have second : m.dispatch v = .next (output p z a) :=
    wrapped wrap (following shape (by omega) j) wide rfl depth (bit shape service y j)
  refine (Offset.Alone.reduce (m := m) alone 2).trans ?_
  rw [Offset.Alone.run,first]
  change Offset.Alone.Duties m (Offset.Alone.run m 1 (between p z a t)
    (registered p z.budget a (request a) t.cells.next)) ↔ _
  change t.cells.next = 2 at idx
  rw [idx,Offset.Alone.run,second]
  unfold finish Constructor.second
  rw [idx]
  rfl

#print axioms bit
#print axioms turns
end Reader.Limit.Decision.FirstWrap.Counter.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
