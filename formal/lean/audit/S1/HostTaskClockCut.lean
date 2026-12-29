import HostTaskCoverageExcluded
import HostTaskRoundLockRelease

/-! Stop the reviewed listener immediately after the mutex constructor.
    That first selection uses the actual handoff. It never consults
    the supplied residual driver or consumes an allocation decision.
    Any driver reporting a fault at the next selection fails strict
    scheduler safety, including a driver reporting a resource limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

def input : HostReserve.VC.Input := {root with budget := {root.budget with steps := 29}}
abbrev packet := actual input grant EchoLimit.fixedInput.tape
def after (p : Schema.Program) (q : Mutex.Start) (d : Request) :=
  registered p input.budget q d 1

def stranded (p : Schema.Program) (q : Mutex.Start) (d : Request) : Bool :=
  let u := after p q d
  q.ctrl.ticks == 28 && u.ctrl.live.fid == 10 && d.atSite.dst == 8 && u.ctrl.ticks == 29 &&
    spent Raw.machine input.budget u.ctrl && (make p input.budget u).isNone &&
    (wrapper p input.budget u).isNone &&
    (wrapper p {input.budget with steps := 30} u).isSome

def inspect (bs : List UInt8) : Option (Schema.Program × Mutex.Start × Request) := do
  let p ← EchoLock.decode bs
  let f ← p.fns[10]?
  guard (p.package == "echo" && p.entry == some 10 && f.params.isEmpty &&
    f.requires.isEmpty && f.body.isSome && f.mayDiverge)
  let .handoff q := Dispatch.start p packet | none
  let d ← make p input.budget q
  guard (stranded p q d)
  let .fault .invalid := (Rounds.workerTail p packet root.budget).dispatch (after p q d) | none
  return (p,q,d)

structure Cut (bs : List UInt8) (p : Schema.Program) (q : Mutex.Start) (d : Request) : Prop where
  decoded : Raw.decodeAll bs = some p
  function : ∃ f body, p.fns[10]? = some f ∧ f.body = some body ∧ f.params = [] ∧
    f.requires = [] ∧ f.mayDiverge = true
  start : Dispatch.read bs packet = .handoff q
  request : make p input.budget q = some d
  atSite : q.ctrl.ticks = 28 ∧ (after p q d).ctrl.live.fid = 10 ∧ d.atSite.dst = 8
  spent : (after p q d).ctrl.ticks = 29 ∧ Raw.Full.spent Raw.machine input.budget (after p q d).ctrl = true
  noMake : make p input.budget (after p q d) = none
  noWrap : wrapper p input.budget (after p q d) = none
  extra : (wrapper p {input.budget with steps := 30} (after p q d)).isSome = true
  old : (Rounds.workerTail p packet root.budget).dispatch (after p q d) = .fault .invalid

theorem checked (ok : inspect bs = some (p,q,d)) : Cut bs p q d := by
  simp only [inspect,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true,List.isEmpty_iff,Option.isSome_iff_exists,
    Option.pure_def] at ok
  obtain ⟨prog,dec,f,slot,_,⟨⟨⟨⟨_,params⟩,req⟩,body,code⟩,flag⟩,rest⟩ := ok
  split at rest <;> try contradiction
  rename_i u hand
  simp only [Option.bind_eq_some_iff,Calls.guarded] at rest
  obtain ⟨request,made,_,clock,active⟩ := rest
  split at active <;> try contradiction
  rename_i bad
  simp only [Option.some.injEq,Prod.mk.injEq] at active
  obtain ⟨rfl,rfl,rfl⟩ := active
  simp only [stranded,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at clock
  obtain ⟨⟨⟨⟨⟨⟨⟨time,fid⟩,dst⟩,done⟩,spentAt⟩,unmade⟩,stopped⟩,extra⟩ := clock
  exact ⟨dec,⟨f,body,slot,code,params,req,flag⟩,by
    simp only [Dispatch.read,EchoLock.decodeExact,dec];exact hand,
    made,⟨time,fid,dst⟩,⟨done,spentAt⟩,unmade,stopped,extra,bad⟩

def pool (q : Mutex.Start) : Mutex.Table :=
  ⟨Tasks.Table.empty.push (.live 10 q),Tasks.Table.empty⟩

theorem Cut.reached (h : Cut bs p q d) (rest : Mutex.Machine) :
    ∃ r, Tasks.Reachable (machine p packet.budget packet.oracle rest)
      (Tasks.initial packet.fid q) (.running r) ∧
      r.tasks.read 1 = some (.live 10 (after p q d)) ∧
      r.cells.read 1 = some d.cell ∧ (after p q d).data.next = q.data.next := by
  have apart : Separate q := by
    have hand := h.start
    simp only [Dispatch.read,EchoLock.decodeExact,h.decoded] at hand
    obtain ⟨_,_,_,opening⟩ := Dispatch.handoff.mp hand
    intro i v
    rw [opening.arrived.1.blank] at v
    contradiction
  have live : (pool q).tasks.read 1 = some (.live 10 q) := rfl
  have initial : Registry p (pool q) := Tasks.Table.valid_empty _
  have pub := issued live initial apart h.request (fallback p input.budget grant rest)
  exact ⟨_,Tasks.Reachable.refl.step pub.step,pub.current,pub.lookup,rfl⟩

theorem Cut.failed (h : Cut bs p q d)
    (fault : rest.dispatch (after p q d) = .fault why) :
    FailedRun bs p packet rest why := by
  obtain ⟨_,run,active,_⟩ := h.reached rest
  refine failedAction h.start run active ?_
  change (machine p input.budget grant rest).dispatch _ = _
  simp [machine,driver,fallback,h.noMake,h.noWrap,fault]

theorem Cut.original (h : Cut bs p q d) :
    FailedRun bs p packet (Rounds.workerTail p packet root.budget) .invalid := h.failed h.old

theorem Cut.excluded [Meaning] (h : Cut bs p q d)
    (fault : (drivers emptyObs input).dispatch (after p q d) = .fault why) :
    ¬ Correct bs p input.next drivers ∧ ¬ AllGoals p input.next drivers := by
  obtain ⟨f,body,slot,code,params,req,_⟩ := h.function
  have good : Static.Admissible p f [] := by constructor <;> simp [params]
  have legal : Requires p f [] := by simp [Requires,Within,req]
  have failure := h.failed fault
  exact ⟨failure.notCovered (input := input) slot code good legal (by decide),
    failure.notTable (input := input) h.decoded slot code good legal (by decide)⟩

theorem Cut.noCertificate (h : Cut bs p q d)
    (fault : (drivers emptyObs input).dispatch (after p q d) = .fault why) :
    ¬ Certified bs p drivers ∧ ¬ Obligations p drivers := by
  constructor
  · rintro ⟨_,⟨m,law⟩,all⟩
    exact (@Cut.excluded _ _ _ _ _ _ m h fault).1 ((all m law).2 input.next)
  · rintro ⟨⟨m,law⟩,all⟩
    exact (@Cut.excluded _ _ _ _ _ _ m h fault).2 ((all m law).2 input.next)

#print axioms checked
#print axioms Cut.reached
#print axioms Cut.failed
#print axioms Cut.original
#print axioms Cut.excluded
#print axioms Cut.noCertificate
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
