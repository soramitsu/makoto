import HostMixedShutdownPassageRoute

/-! A listener instruction away from site 72 can only be a
    scheduled task action. Notifications, including delivery to
    a sleeping parent, preserve the parent task entry. -/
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

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {d : Raw.Budget}

theorem parkPC {ctrl : Listener.Positive.Ctrl}
    (switched : Listener.Positive.Switched p d v ctrl) : Again.atPC v = 72 := by
  obtain ⟨_,selected⟩ := switched.choice
  obtain ⟨window,tail,loc,next,stack,read⟩ := selected.site
  simp [Again.atPC,stack,Raw.Full.place,read,Listener.Positive.target]

theorem retryPC {x : Raw.Full.Value}
    (again : Listener.Positive.Retried p d v x w) : Again.atPC v = 72 := by
  obtain ⟨_,_,_,switched,_⟩ := again.trace
  exact parkPC switched

theorem parentTurn (live : j.pool.tasks.read 1 = some (.live 10 v))
    (ev : Signal.Event p worker d m j k u) (main : Signal.slot k = 1)
    (away : Again.atPC v ≠ 72) :
    Tasks.Fire m j.pool 1 10 (m.dispatch v) (.running u.pool) := by
  cases ev with
  | @select t i tag q grant same who free run =>
    change i = 1 at main
    subst i
    cases Option.some.inj (live.symm.trans who)
    exact run
  | signal notice => exact False.elim (notice.worker main)
  | park _ slept =>
    cases slept with
    | blocked who park _ _ =>
      cases Option.some.inj (live.symm.trans who)
      exact False.elim (away (parkPC park))
    | cancelled who _ again | early who _ _ again =>
      cases Option.some.inj (live.symm.trans who)
      exact False.elim (away (retryPC again))
  | wake who _ again =>
    cases Option.some.inj (live.symm.trans who)
    exact False.elim (away (retryPC again))

theorem background (live : j.pool.tasks.read 1 = some (.live 10 v))
    (low : 1 < j.pool.tasks.next) (ev : Signal.Event p worker d m j k u)
    (off : Signal.slot k ≠ 1) : u.pool.tasks.read 1 = some (.live 10 v) := by
  cases ev with
  | select same _ _ fire =>
    obtain ⟨_,keep|⟨_,_,_,bad⟩⟩ := Duration.frame low (Ne.symm off) fire
    · exact keep.trans live
    rw [live] at bad
    cases bad
  | signal notice =>
    rw [notice.after]
    simp [Signal.done,Tasks.Table.put,Ne.symm notice.worker,live]
  | park | wake => exact False.elim (off rfl)

theorem RouteBound.advances (h : RouteBound p m v n)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (running : j.main.cancelled = false) (low : 1 < j.pool.tasks.next)
    (valid : PoolCounter.Valid j.pool) (law : PoolCounter.Law m)
    (ev : Signal.Event p worker d m j k u) (main : Signal.slot k = 1) :
    Drain.Settled p j ∨
      (0 < n ∧ ∃ w, u.pool.tasks.read 1 = some (.live 10 w) ∧ RouteBound p m w (n-1)) := by
  cases h with
  | done src ready late =>
    exact .inl ⟨valid,_,_,_,_,_,_,3,src,running,v,live,late,.poll ready⟩
  | localStep away next later =>
    have fire := parentTurn live ev main away
    rw [next] at fire
    obtain ⟨pool,state⟩ := u
    cases fire
    exact .inr ⟨Nat.zero_lt_succ _,_,rfl,later⟩
  | launch away start resume =>
    have fire := parentTurn live ev main away
    rw [start] at fire
    obtain ⟨pool,state⟩ := u
    cases fire with
    | spawnNo => exact .inr ⟨Nat.zero_lt_succ _,_,rfl,resume none⟩
    | spawnYes =>
      refine .inr ⟨Nat.zero_lt_succ _,_,?_,resume (some j.pool.tasks.next)⟩
      simp [Tasks.Table.push,Tasks.Pool.resume,Tasks.Table.put,Nat.ne_of_lt low]
  | add away charge resume =>
    have fire := parentTurn live ev main away
    rw [charge] at fire
    obtain ⟨x,cell,range⟩ := valid.cell
    have eq := Tasks.State.running.inj ((EchoCounter.transition law.add cell).mp fire)
    refine .inr ⟨Nat.zero_lt_succ _,_,?_,resume x range⟩
    rw [eq]
    rfl

#print axioms parkPC
#print axioms retryPC
#print axioms parentTurn
#print axioms background
#print axioms RouteBound.advances
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
