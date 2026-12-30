import HostMixedCapacityReady
import HostTaskVariableInstall

/-! Identify the two service entry points from the actual parent.
    Neither point is a constructor or a copy. A zero connection
    limit skips the extra task_current service turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

structure Target (a : Mutex.Start) : Prop where
  current : Constructor.current a = none
  ordinary : sharedCopy a = false
  reader : eligible a = true

theorem atDecision (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (atTest : a.ctrl = OptionStep.frame body 17 n) :
    Target a := by
  obtain ⟨loc,test⟩ := source.test
  have fetch : Raw.machine.fetch ⟨body,17⟩ =
      some (⟨.Let 18 (testZero .Eq),25,loc⟩,⟨body,18⟩) := by
    simp [Raw.machine,Raw.advance,test]
  have idle : Constructor.current a = none := by
    simp only [Constructor.current,atTest,OptionStep.frame,fetch]
    rfl
  refine ⟨idle,?_,?_⟩
  · simp only [sharedCopy,atTest,OptionStep.frame,fetch]
    rfl
  · simp [eligible,idle,atTest,OptionStep.frame,base.caller.active,
      Raw.Full.place,fetch,vacant,show a.data.host.calls.live.store.locals[12]? = some empty
        from live.mutex, show a.data.host.calls.live.store.locals[17]? = some empty from live.counter]

theorem noWaiter (live : Local p f (store a) fd 0) :
    openAt p level a = none := by
  cases hit : openAt p level a with
  | none => rfl
  | some u =>
    simp only [openAt,Listener.Positive.setup,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,_,_,v,found,_⟩ := hit
    obtain ⟨eq,pos,_⟩ := Listener.Positive.positive found
    rw [live.limit] at eq
    simp only [number,Option.some.injEq,Value.node.injEq,Kind.number.injEq] at eq
    omega

theorem atHeader (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (loop : Raw.Retry.listener body = some l) :
    let u := headerAt a body l n cap
    Target u ∧ openAt p level u = none := by
  intro u
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  have active : Listener.Positive.active u = true := base.active (typedSeed live source).2 _ _
  have id : u.data.host.calls.live.fid = 10 := base.caller.active
  have idle : Constructor.current u = none := rfl
  have ready : eligible u = true := by
    have topSite : Listener.Configured.loopTop u = true := by
      simp [Listener.Configured.loopTop,u,headerAt,top,Mutex.movedTo,site]
    have main : u.ctrl.live.fid = 10 := rfl
    simp [eligible,idle,main,id,Listener.Positive.vacantOf active,topSite]
  refine ⟨⟨idle,rfl,ready⟩,?_⟩
  cases hit : openAt p level u with
  | none => rfl
  | some v =>
    simp only [openAt,Listener.Positive.setup,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,_,_,_,_,_,first,_⟩ := hit
    rw [Listener.Positive.steps] at first
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at first
    obtain ⟨_,_,_,one,_⟩ := first
    rw [runPathAt] at one
    have wrong : Raw.Full.place Raw.machine u.ctrl.live.stack ≠ 25 := by
      simp [Raw.Full.place,u,headerAt,top,Mutex.movedTo,site]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,beq_iff_eq] at one
    exact False.elim (wrong one.choose_spec.1.1.1)

#print axioms atDecision
#print axioms noWaiter
#print axioms atHeader
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
