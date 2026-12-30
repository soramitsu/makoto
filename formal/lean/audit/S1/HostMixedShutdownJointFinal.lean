import HostMixedShutdownJointDelay

/-! At site 71, every successful nonterminal continuation consists entirely of worker turns. The parent remains ready to return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}

variable {n : Nat} {ks : List Turn}

structure Final (p : Schema.Program) (level minimum slice : Nat) (m : Mutex.Machine)
    (j : Signal.Joint) (v : Mutex.Start) : Prop where
  parent : j.pool.tasks.read 1 = some (.live 10 v)
  bound : 1 < j.pool.tasks.next
  active : Cooperative.Active j.main
  site : Again.atPC v = 71
  noWait : Listener.Positive.branch v false = none
  finish : Listener.Positive.finish p (time level minimum slice v) v = some (.ret (number 0 .U8))
  dispatch : m.dispatch v = .ret (number 0 .U8)

theorem atReturn (choice : Choice p f body z v fd cap total true) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (bound : 1 < j.pool.tasks.next) (active : Cooperative.Active j.main)
    (wide : 4 ≤ slice) (level minimum : Nat) (worker : Raw.Budget)
    (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    Final p level minimum slice (FirstPair.machineAt p level minimum slice worker base caller o)
      j v := by
  have paid : v.ctrl.ticks + 4 ≤ (time level minimum slice v).steps := by
    simp only [time,Listener.allowance]; omega
  have done := choice.finish src paid
  refine ⟨live,bound,active,by rw [Again.atPC,choice.ctrl]; rfl,?_,done,
    choice.dispatch late done worker base caller o⟩
  have off : Listener.Positive.blocked v false = false := by
    rw [Listener.Positive.blocked,choice.ctrl]
    rfl
  simp [Listener.Positive.branch,off,guard]

theorem Final.backgroundOnly (h : Final p level minimum slice m j v)
    (hit : step p level minimum slice worker m j now k = some u) : background k = true := by
  cases k with
  | select i grant =>
    by_cases eq : i = 1
    · subst i
      simp only [step,route,h.parent,h.site,show ¬71 = 72 by decide,ite_false,
        Signal.step,Signal.turn,Signal.select,h.dispatch,Tasks.Selection.next,
        Tasks.mainId,ite_true] at hit
      simp at hit
    exact bne_iff_ne.mpr eq
  | signal => rfl
  | park time =>
    simp [step,route,Signal.step,Signal.sleep,h.parent,Listener.Positive.sleep,
      Listener.Positive.park,h.noWait,Option.bind_eq_some_iff,Calls.guarded] at hit
  | wake =>
    simp [step,route,Signal.step,Signal.resume,h.parent,Listener.Positive.wake,
      h.active.2.1,guard] at hit

theorem Final.kept (h : Final p level minimum slice m j v)
    (path : Delay (Signal.retiring p worker m) j.pool (.running u.pool))
    (active : Cooperative.Active u.main) : Final p level minimum slice m u v := by
  obtain ⟨live,bound⟩ := path.live h.parent h.bound
  exact ⟨live,bound,active,h.site,h.noWait,h.finish,h.dispatch⟩

theorem Final.replayed (h : Final p level minimum slice m j v)
    (law : Signal.Origins p worker m)
    (hit : replay p level minimum slice worker m j ks = some (u,n)) :
    (ks.map Prod.snd).all background = true ∧
      Delay (Signal.retiring p worker m) j.pool (.running u.pool) ∧
      Final p level minimum slice m u v := by
  induction ks generalizing j n with
  | nil => cases hit; exact ⟨rfl,.start,h⟩
  | cons turn ks ih =>
    obtain ⟨now,k⟩ := turn
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨a,first,_,_,rest,rfl,rfl⟩ := hit
    have only := h.backgroundOnly first
    obtain ⟨head,active⟩ := delayed law h.active only first
    obtain ⟨workers,tail,last⟩ := ih (h.kept head active) rest
    exact ⟨by simp [only,workers],head.append tail,last⟩

#print axioms atReturn
#print axioms Final.backgroundOnly
#print axioms Final.replayed
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
