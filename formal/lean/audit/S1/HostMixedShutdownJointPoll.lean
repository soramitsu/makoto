import HostMixedShutdownJointOrigin
import HostWorkerSignalEntry

/-! Two real joint selections of a ready parent use the scheduled cell. The result is a checked zero exit or a pending cooperative park. -/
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

def withParent (j : Signal.Joint) (v : Mutex.Start) : Signal.Joint :=
  ⟨j.pool.resume 1 10 v,j.main⟩

theorem parent (live : j.pool.tasks.read 1 = some (.live 10 v))
    (active : Cooperative.Active j.main) (ordinary : Again.atPC v ≠ 72)
    (hit : Signal.select p worker m j.pool 1 10 v yes = some s) (level minimum slice now : Nat) :
    step p level minimum slice worker m j now (.select 1 yes) = some ⟨s,j.main⟩ := by
  simp [step,route,live,ordinary,Signal.step,Signal.turn,Signal.available,active.1,
    active.2.1,active.2.2,hit,guard]

private def agrees (first : Option Mutex.Act) (second : Mutex.Act) : Bool :=
  match first,second with
  | some (.ret x),.ret y => x == y
  | _,_ => false

private theorem equalReturn {first : Option Mutex.Act} {second : Mutex.Act}
    (value : Raw.Full.Value) (hit : first = some (.ret value)) (done : second = .ret value) :
    agrees first second = true := by
  subst first second
  exact beq_self_eq_true value

theorem zero (live : j.pool.tasks.read 1 = some (.live 10 v))
    (active : Cooperative.Active j.main)
    (hit : Listener.Positive.finish p (time level minimum slice v) v = some (.ret (number 0 .U8)))
    (done : m.dispatch v = .ret (number 0 .U8)) :
    Signal.zero p (clock level minimum slice j) m j = true := by
  have answer : Listener.Configured.returnedZero p (time level minimum slice v) m v = true :=
    equalReturn (number 0 .U8) hit done
  simp only [Signal.zero,clock,live,active.1,active.2.1,active.2.2,answer]
  rfl

theorem poll (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (active : Cooperative.Active j.main)
    (cell : j.pool.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (range : 0 ≤ x ∧ x < 2^64) (wide : 4 ≤ slice)
    (level minimum : Nat) (worker : Raw.Budget) (base : Mutex.Machine)
    (caller : Raw.Budget) (o : Heap.Oracle) (now : Nat) (yes : Bool) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    let a := Listener.Positive.resume p (time level minimum slice v) v x
    ∃ w, step p level minimum slice worker m j now (.select 1 yes) = some (withParent j a) ∧
      step p level minimum slice worker m (withParent j a) now (.select 1 yes) =
        some (withParent j w) ∧
      Round p f body z v w fd cap total x m j.pool (withParent j w).pool ∧
      if x ≥ (total : Int) then
        Signal.zero p (clock level minimum slice (withParent j w)) m (withParent j w) = true
      else Pending p (time level minimum slice w) f body z w fd cap total := by
  intro m a
  let b := time level minimum slice v
  have paid : v.ctrl.ticks < b.steps := by simp only [b,time,Listener.allowance]; omega
  obtain ⟨w,next,round⟩ := h.snapshot src late live cell range (by omega : 2 ≤ slice)
    level minimum worker base caller o
  have issue : m.dispatch v = .atomic 2 3 (.load (Listener.Positive.save p b v 46)) :=
    h.dispatch late (h.load src paid) worker base caller o
  have request : Signal.select p worker m j.pool 1 10 v yes =
      some (j.pool.resume 1 10 a) := by
    simp only [Signal.select,issue,Tasks.Selection.next,Tasks.Selection.readCell_iff.mpr cell,
      Option.map_some,Tasks.Atomic.commit,Delay.unchanged cell]
    rfl
  have arrived : (withParent j a).pool.tasks.read 1 = some (.live 10 a) := by
    simp [withParent,Tasks.Pool.resume,Tasks.Table.put]
  have go : m.dispatch a = .next w := next
  have compare : Signal.select p worker m (withParent j a).pool 1 10 a yes =
      some (j.pool.resume 1 10 w) := by
    simp only [Signal.select,go,Tasks.Selection.next,withParent,Delay.resumeTwice]
  have loaded : Loaded p f body z a fd cap total x := (h.resume src paid range).1
  have first : Again.atPC v = 68 := by rw [Again.atPC,h.ctrl]; rfl
  have second : Again.atPC a = 69 := by rw [Again.atPC,loaded.ctrl]; rfl
  refine ⟨w,parent live active (by omega) request level minimum slice now,
    parent arrived active (by omega) compare level minimum slice now,round,?_⟩
  have choice := round.choice
  have paidEnd : w.ctrl.ticks + 4 ≤ (time level minimum slice w).steps := by
    simp only [time,Listener.allowance]; omega
  split
  · rename_i enough
    rw [decide_eq_true enough] at choice
    have finish := choice.finish src paidEnd
    have done : m.dispatch w = .ret (number 0 .U8) :=
      choice.dispatch (by have := round.elapsed; omega) finish worker base caller o
    exact zero (j := withParent j w) round.active active finish done
  · rename_i short
    rw [decide_eq_false short] at choice
    exact choice.pending src (by omega)

#print axioms parent
#print axioms poll
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
