import HostMixedShutdownPublicationMutex

/-! The counter publication draws the second allocator bit. If
    granted, identify the entire table after its option instruction
    with the launch table used by the listener drain theorem. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Publication
open Mutex.Accept
open Passage (parkPC retryPC)
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {cap total n added now : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {a : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {s t r₀ : Mutex.Table} {d : Raw.Budget}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

theorem counter (h : Context p req r x q addr cap) (layout : Counter.Layout p r x q g w)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let v := node req r x q addr y
    let z := reference req service v.ctrl.ticks
    let m := model p req service level minimum slice worker
    let t := Counter.before p z r x q addr y job
    if Both.allows req service v.ctrl.ticks 6 1 then
      Chain p worker m t 3 (Counter.launch v job (Decision.code r x q))
    else Refused p worker m t 2 := by
  intro v z m t
  have valid : Context p z r x q addr cap := context h _ _
  have seen : make p z.budget (node z r x q addr y) = some job := funded mk service
  have large : (position r x q y).ticks+2+3+1 < z.budget.steps := Nat.lt_succ_self _
  have room : (position r x q y).ticks+2+3 < z.budget.steps := by omega
  have paid : (position r x q y).ticks+1 < z.budget.steps := by omega
  have which := (FirstWrap.Renew.slot valid layout.options filled (by omega) seen).1
  let a := Counter.start p z r x q addr y job
  let b := registered p z.budget a (Counter.request a) 2
  let u := Counter.output p z a
  let s := Counter.between p z a t
  let result := Counter.finish p z a t
  obtain ⟨only,_,idx,_⟩ := Counter.base seen paid m
  change Only t a at only
  change t.cells.next = 2 at idx
  have ctor : make p z.budget a = some (Counter.request a) :=
    Counter.construct valid layout seen which room
  have wrap : wrapper p z.budget b = some Constructor.Echo.word :=
    Counter.packed valid layout seen which large
  have off : Counter.Renew.Off a := Counter.Renew.initial layout
  have away : Counter.Renew.Off b := Counter.Renew.following layout room job
  have small : 0 < slice := by omega
  have create : m.dispatch a = .newCell (Counter.request a).cell
      (registered p z.budget a (Counter.request a)) :=
    Counter.Renew.issued (mode := .resuming) (req := req) ctor off small rfl depth
  have first : Sole p worker m t (some s) := register only
    (by rcases off.1 with at18|at19 <;> unfold Again.atPC <;> omega) create
  have bit : Counter.Renew.policy req service b = z.oracle b.data.next := by
    have at19 : b.ctrl = counterAt (Decision.code r x q) 14
        ((position r x q y).ticks+2+3+1) := Counter.advances layout room job
    have next : b.data.next = req.next+1 := rfl
    rw [Counter.Renew.policy,at19,next]
    exact (bits req service v.ctrl.ticks).2.symm
  have out : m.dispatch b = .next u :=
    Counter.Renew.wrapped (mode := .resuming) (req := req) (ref := z.oracle)
      wrap away small rfl depth bit
  have live : Only s b := by
    unfold s Counter.between Constructor.update
    rw [idx]
    exact only.resume _
  have second : Sole p worker m s (some result) := by
    have eq : result = s.resume 1 10 u := by
      unfold result Counter.finish Constructor.second
      rw [idx]
      rfl
    rw [eq]
    exact follow live (by rcases away.1 with at18|at19 <;> unfold Again.atPC <;> omega) out
  have last : Only result u := Counter.single only idx p z
  have scan := (FirstWrap.sites valid layout.options).2.2.2.2.2
  have notPark : Again.atPC u ≠ 72 := fun eq =>
    (by decide : OptionStep.chooseAt .atomic ≠ 72)
      ((OptionStep.away (v := u) (Counter.positionAfter layout large job) scan).1.symm.trans eq)
  have step := Counter.scheduled (service := service) (level := level) (minimum := minimum)
    (worker := worker) (mode := .resuming) valid layout filled seen which large wide
    req.budget req.oracle
  rw [(bits req service v.ctrl.ticks).2] at step
  dsimp only at step
  split
  next yes =>
    rw [if_pos yes] at step
    have eq : Counter.afterGrant p z a t (Decision.code r x q) =
        Counter.launch v job (Decision.code r x q) := Counter.concrete seen which paid m
    rw [← eq]
    exact .more first (.more second (.more (follow last notPark step) (.done _)))
  next no =>
    rw [if_neg no] at step
    exact ⟨result,.more first (.more second (.done _)),⟨u,last,notPark,step⟩⟩

#print axioms counter
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
