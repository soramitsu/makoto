import HostMixedShutdownPublicationBudget

/-! The mutex constructor and publication take two forced turns.
    The option instruction either returns 2 or reaches the counter
    constructor in one additional turn. -/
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

theorem mutex (h : Context p req r x q addr cap) (ok : FirstWrap.acceptsOption p = true)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let v := node req r x q addr y
    let z := reference req service v.ctrl.ticks
    let m := model p req service level minimum slice worker
    if Both.allows req service v.ctrl.ticks 1 0 then
      Chain p worker m (freshTable v) 3 (Counter.before p z r x q addr y job)
    else Refused p worker m (freshTable v) 2 := by
  intro v z m
  have valid : Context p z r x q addr cap := context h _ _
  have seen : make p z.budget (node z r x q addr y) = some job := funded mk service
  have time : v.ctrl.ticks < req.budget.steps := by
    obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
    exact call.room
  have paid : (position r x q y).ticks+1 < z.budget.steps := by
    change v.ctrl.ticks+1 < v.ctrl.ticks+7
    omega
  obtain ⟨which,cell⟩ := FirstWrap.Renew.slot h ok filled time mk
  have wrap := FirstWrap.packed valid (FirstWrap.sites valid ok).1 seen which cell paid
  let a := registered p z.budget v job 1
  let t := Decision.table p z.budget v job
  let u := FirstWrap.publishedAt p z v job
  let s := FirstWrap.resume p z v job
  have issue : m.dispatch v = .newCell job.cell (registered p z.budget v job) :=
    Counter.Renew.create (u := req.budget) seen rfl time _ _
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared seen).source
  have firstSite : Again.atPC v = 12 := call.site.trans (congrArg Constructor.Site.pos which)
  have first : Sole p worker m (freshTable v) (some t) :=
    register (alone v) (by rw [firstSite];decide) issue
  have secondSite : Again.atPC a = 13 := (Constructor.fetched (Constructor.verified wrap).fetched).site
  have tick : a.ctrl.ticks = v.ctrl.ticks+1 := call.tick
  have out : m.dispatch a = .next u := by
    by_cases room : a.ctrl.ticks < req.budget.steps
    · have bit : req.oracle a.data.next = z.oracle a.data.next := by
        change req.oracle req.next = z.oracle z.next
        rw [(bits req service v.ctrl.ticks).1]
        rw [tick] at room
        simp [Both.allows,room]
      exact Counter.Renew.publish (u := req.budget) wrap rfl room bit _
    have bit : service.oracle a.data.next = z.oracle a.data.next := by
      change service.oracle req.next = z.oracle z.next
      rw [(bits req service v.ctrl.ticks).1]
      rw [tick] at room
      simp [Both.allows,room]
    exact FirstWrap.Renew.dispatch (mode := .resuming) wrap (Nat.le_of_not_gt room) (by omega)
      depth bit
  have eq : s = t.resume 1 10 u := by
    rw [show s = FirstWrap.resume p z v job from rfl,FirstWrap.resume,
      if_pos (show v.ctrl.ticks+1 < z.budget.steps from paid)]
    rfl
  have only : Only t a := (alone v).resume a
  have second : Sole p worker m t (some s) := by
    rw [eq]
    exact follow only (by rw [secondSite];decide) out
  have last : Only s u := by rw [eq];exact only.resume _
  obtain ⟨away,step⟩ := choose (service := service) (level := level) (minimum := minimum)
    (worker := worker) valid ok filled paid seen wide req.budget req.oracle
  rw [(bits req service v.ctrl.ticks).1] at step
  split
  next yes =>
    rw [if_pos yes] at step
    exact .more first (.more second (.more (follow last away step) (.done _)))
  next no =>
    rw [if_neg no] at step
    exact ⟨s,.more first (.more second (.done _)),⟨u,last,away,step⟩⟩

#print axioms mutex
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
