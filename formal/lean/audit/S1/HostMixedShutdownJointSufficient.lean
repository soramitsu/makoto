import HostMixedShutdownJointDecided

/-! A sufficient scheduled load on the installed driver admits the zero exit after arbitrary finite worker delays on either side of the comparison. -/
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

variable {service : HostBox.Request emptyObs}

theorem sufficient (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (bound : 1 < j.pool.tasks.next) (active : Cooperative.Active j.main)
    (cell : CounterAt j.pool x) (enough : x ≥ (total : Int)) (wide : 4 ≤ slice)
    (service : HostBox.Request emptyObs) (level minimum : Nat)
    (worker caller : Raw.Budget) (o : Heap.Oracle) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let r := Signal.retiring p worker m
    let a := Listener.Positive.resume p (time level minimum slice v) v x
    let loaded := withParent j a
    (∀ now yes, step p level minimum slice worker m j now (.select 1 yes) = some loaded) ∧
      Tasks.Step r (.running j.pool) (.running loaded.pool) ∧
      (∃ w, Decided p level minimum slice m loaded a w ∧
        w.ctrl.ticks = v.ctrl.ticks+3 ∧ w.aux = v.aux) ∧
      (Delay.Clean r j.pool → Offset.Alone.Safe r (.running loaded.pool)) := by
  intro m r a loaded
  let b := time level minimum slice v
  let base := Clock.renew p service minimum slice worker
  have range : 0 ≤ x ∧ x < 2^64 := of_decide_eq_true cell.2
  have paid : v.ctrl.ticks < b.steps := by simp only [b,time,Listener.allowance]; omega
  obtain ⟨w,next,round⟩ := h.snapshot src late live cell.1 range (by omega : 2 ≤ slice)
    level minimum worker base caller o
  have issue : m.dispatch v = .atomic 2 3 (.load (Listener.Positive.save p b v 46)) :=
    h.dispatch late (h.load src paid) worker base caller o
  have action : r.dispatch v = .atomic 2 3 (.load (Listener.Positive.save p b v 46)) := by
    change Signal.action p worker v (m.dispatch v) = _
    rw [issue]
    rfl
  have move : Tasks.Step r (.running j.pool) (.running loaded.pool) := by
    apply Tasks.Step.schedule live
    rw [action]
    exact Delay.poll r cell.1 (Listener.Positive.save p b v 46)
  have choice := round.choice
  rw [decide_eq_true enough] at choice
  have arrived : loaded.pool.tasks.read 1 = some (.live 10 a) := by
    simp [loaded,withParent,Tasks.Pool.resume,Tasks.Table.put]
  have stored : Loaded p f body z a fd cap total x := (h.resume src paid range).1
  have done : Final p level minimum slice m (withParent loaded w) w := by
    refine atReturn (j := withParent loaded w) choice src (by have := round.elapsed; omega) ?_ bound
      active wide level minimum worker base caller o
    simp [withParent,Tasks.Pool.resume,Tasks.Table.put]
  have decided : Decided p level minimum slice m loaded a w :=
    ⟨arrived,by rw [Again.atPC,stored.ctrl]; rfl,next,done⟩
  refine ⟨?_,move,⟨w,decided,round.elapsed,round.held⟩,
    fun clean => (decided.retiring worker).safe.mpr (clean.resume live bound a)⟩
  intro now yes
  obtain ⟨_,step,_⟩ := poll h src late live active cell.1 range wide
    level minimum worker base caller o now yes
  exact step

private theorem reachThrough {start mid last : PoolState emptyObs}
    (prior : Tasks.Reachable m start mid) (tail : Tasks.Reachable m mid last) :
    Tasks.Reachable m start last := by
  induction tail with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem Decided.returnAfter {n adds : Nat} {pre post : List Turn} {last : Signal.Joint}
    (h : Decided p level minimum slice m j a w)
    (law : Signal.Origins p worker m) (others : (pre.map Prod.snd).all background = true)
    (before : replay p level minimum slice worker m j pre = some (u,n))
    (after : replay p level minimum slice worker m (withParent u w) post = some (last,adds)) :
    let r := Signal.retiring p worker m
    (∀ now yes, step p level minimum slice worker m u now (.select 1 yes) =
      some (withParent u w)) ∧
      (post.map Prod.snd).all background = true ∧
      Exit p level minimum slice m last w ∧ Exit p level minimum slice r last w ∧
      Tasks.Reachable r (.running j.pool) (.exit (number 0 .U8)) ∧
      (Delay.Clean r j.pool → Offset.Alone.Safe r (.running last.pool)) := by
  intro r
  obtain ⟨ready,reach,_⟩ := h.delayed law others before
  obtain ⟨only,path,final⟩ := ready.final.replayed law after
  have prior : Tasks.Reachable r (.running j.pool) (.running last.pool) :=
    reachThrough reach path.reachable
  have exit := (final.retiring worker).exit
  exact ⟨ready.compare worker,only,final.exit,exit,.step prior exit.ends.2.2,
    fun clean => later prior ((h.retiring worker).safe.mpr clean)⟩

#print axioms sufficient
#print axioms Decided.returnAfter
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
