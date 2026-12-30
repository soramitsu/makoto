import HostMixedShutdownPublicationExit

/-! Use seven ticks of reference time to expose the two allocator
    answers. Their values still come from the actual caller or
    the renewing service at the original tick and heap cursor. -/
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

abbrev model (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) :=
  PoolCounter.installed p service level minimum slice worker req.budget req.oracle

def reference (req service : HostBox.Request emptyObs) (n : Nat) :=
  {req with
    budget := {req.budget with steps := n+7}
    oracle := fun i =>
      if i = req.next then Both.allows req service n 1 0 else Both.allows req service n 6 1}

theorem bits (req service : HostBox.Request emptyObs) (n : Nat) :
    let z := reference req service n
    z.oracle z.next = Both.allows req service n 1 0 ∧
      z.oracle (z.next+1) = Both.allows req service n 6 1 := by
  simp [reference]

theorem context (h : Context p req r x q addr cap)
    (service : HostBox.Request emptyObs) (n : Nat) :
    Context p (reference req service n) r x q addr cap := by
  have run := h.first
  exact ⟨h.toShape,⟨run.shape,run.parent,run.child,run.depth,run.deep,run.run,run.word⟩,
    h.second,h.frame⟩

theorem funded (mk : make p req.budget (node req r x q addr y) = some job)
    (service : HostBox.Request emptyObs) :
    let z := reference req service (position r x q y).ticks
    make p z.budget (node z r x q addr y) = some job := by
  intro z
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  have large : (node req r x q addr y).ctrl.ticks < z.budget.steps := by
    change (position r x q y).ticks < (position r x q y).ticks+7
    omega
  exact (Clock.sameMake call.room large rfl p job 1).1.trans mk

theorem follow (only : Only s v) (away : Again.atPC v ≠ 72) (next : m.dispatch v = .next a) :
    Sole p worker m s (some (s.resume 1 10 a)) := by
  refine ⟨v,only,away,fun grant => ?_⟩
  rw [Signal.select,next]
  rfl

theorem register (only : Only s v) (away : Again.atPC v ≠ 72)
    (next : m.dispatch v = .newCell job.cell (registered p d v job)) :
    Sole p worker m s (some (Constructor.update p d v job s 1 10)) := by
  refine ⟨v,only,away,fun grant => ?_⟩
  rw [Signal.select,next]
  rfl

theorem choose (h : Context p req r x q addr cap) (ok : FirstWrap.acceptsOption p = true)
    (filled : Filled p r x y) (room : (position r x q y).ticks+1 < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some job) (wide : 3 ≤ slice)
    (b : Raw.Budget) (o : Heap.Oracle) :
    let a := node req r x q addr y
    let m := PoolCounter.installed p service level minimum slice worker b o
    let u := FirstWrap.publishedAt p req a job
    Again.atPC u ≠ 72 ∧
      m.dispatch u = if req.oracle req.next then .next (Counter.start p req r x q addr y job)
        else .ret (number 2 .U8) := by
  intro a m u
  let budget : Raw.Budget := ⟨(position r x q y).ticks+2+3,req.budget.depth⟩
  have paid : (position r x q y).ticks+2+(if req.oracle req.next then 3 else 2) ≤ budget.steps := by
    unfold budget
    split <;> simp
  have fit := FirstWrap.loaded h ok filled mk
  have ctrl := FirstWrap.positionAfter h (FirstWrap.sites h ok).1 room job
  have scan := (FirstWrap.sites h ok).2.2.2.2.1
  have slots := FirstWrap.active h ok filled room mk
  obtain ⟨_,seen,_,_,branch⟩ := FirstWrap.switched h ok filled m room paid
  rw [Option.some.inj (seen.symm.trans mk)] at branch
  refine ⟨fun eq => (by decide : OptionStep.chooseAt .mutex ≠ 72)
    ((OptionStep.away ctrl scan).1.symm.trans eq),?_⟩
  split
  next yes =>
    rw [if_pos yes] at branch
    exact OptionStep.scheduled (mode := .resuming) fit ctrl scan slots wide branch.1 (Nat.le_refl _)
      b o service minimum level worker
  next no =>
    rw [if_neg no] at branch
    obtain ⟨v,denied,cost,_⟩ := branch
    exact OptionStep.scheduled (mode := .resuming) fit ctrl scan slots wide denied (by
      change v.ctrl.ticks ≤ _
      rw [cost]
      exact Nat.le_succ _) b o service minimum level worker

#print axioms bits
#print axioms context
#print axioms funded
#print axioms follow
#print axioms register
#print axioms choose
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
