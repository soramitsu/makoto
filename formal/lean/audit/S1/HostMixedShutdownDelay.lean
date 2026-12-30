import HostMixedPollingDelay
import HostMixedShutdownSolo

/-! Changing a live parent's continuation leaves worker-only safety intact. A waiting return still admits every finite worker prefix. -/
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

namespace Delay

theorem append (first : Delay m t (.running s)) (second : Delay m s out) :
    Delay m t out := by
  induction second with
  | start => exact first
  | other _ worker live turn ih => exact .other ih worker live turn

theorem Clean.after (h : Clean m t) (path : Delay m t (.running s)) : Clean m s :=
  fun e last => h e (path.append last)

theorem transfer (path : Delay m t out) (parent : t.tasks.read 1 = some (.live 10 v))
    (bound : 1 < t.tasks.next) (w : Mutex.Start) :
    ∃ z, Delay m (t.resume 1 10 w) z ∧ Tasks.Local.Lag 1 10 v w out z := by
  induction path with
  | start => exact ⟨_,.start,.waiting parent bound⟩
  | @other s z i tag q _ worker active turn ih =>
    obtain ⟨y,path,pair⟩ := ih
    cases pair with
    | same => exact ⟨_,.other path worker active turn,.same _⟩
    | waiting live fresh =>
      have kept : (s.resume 1 10 w).tasks.read i = some (.live tag q) := by
        simp [Tasks.Pool.resume,Tasks.Table.put,worker,active]
      obtain ⟨_,fire,lag⟩ := Tasks.Local.other live fresh worker turn w
      exact ⟨_,.other path worker kept fire,lag⟩

theorem resumeTwice (t : Mutex.Table) (a w : Mutex.Start) :
    (t.resume 1 10 a).resume 1 10 w = t.resume 1 10 w := by
  change (⟨_,_⟩ : Mutex.Table) = ⟨_,_⟩
  congr 1
  simp only [Tasks.Table.put]
  congr 1
  funext i
  by_cases same : i = 1 <;> simp [same,Tasks.Pool.resume,Tasks.Table.put]

theorem resumeLive (parent : t.tasks.read 1 = some (.live 10 v)) : t.resume 1 10 v = t := by
  have same : (t.resume 1 10 v).tasks.read = t.tasks.read := by
    funext i
    by_cases eq : i = 1 <;> simp [Tasks.Pool.resume,Tasks.Table.put,eq,parent]
  change (⟨⟨t.tasks.next,(t.resume 1 10 v).tasks.read⟩,t.cells⟩ : Mutex.Table) = _
  rw [same]

theorem Clean.resume (h : Clean m t) (parent : t.tasks.read 1 = some (.live 10 v))
    (bound : 1 < t.tasks.next) (w : Mutex.Start) : Clean m (t.resume 1 10 w) := by
  intro e path
  have live : (t.resume 1 10 w).tasks.read 1 = some (.live 10 w) := by
    simp [Tasks.Pool.resume,Tasks.Table.put]
  obtain ⟨_,bad,lag⟩ := path.transfer live bound v
  cases lag
  rw [resumeTwice,resumeLive parent] at bad
  exact h e bad

theorem returning (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    {value : Raw.Full.Value} (turn : m.dispatch v = .ret value) :
    Offset.Alone.Safe m (.running t) ↔ Clean m t := by
  rw [enabled parent bound turn (fun _ _ => ⟨_,.exit rfl⟩)]
  refine ⟨And.left,fun clean => ⟨clean,?_⟩⟩
  intro s _ z fire
  cases fire with
  | exit => exact exitSafe
  | finish ne => exact False.elim (ne rfl)

#print axioms append
#print axioms transfer
#print axioms Clean.resume
#print axioms returning
end Delay
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
