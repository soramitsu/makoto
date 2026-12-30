import HostMixedShutdownWorkerLocal

/-! A worker can be interrupted before or after its atomic turn.
    Only successful births require a new local proof, even when
    many other workers have already completed. -/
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

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

theorem Duty.carry (h : Duty p worker m w) (law : PoolCounter.Law m)
    (stats : GoodStats r) (valid : PoolCounter.Valid r) (fire : Tasks.Fire m r i 14 (m.dispatch w) (.running t))
    (live : t.tasks.read i = some (.live 14 q)) : Duty p worker m q := by
  cases h with
  | resume go later =>
    rw [go] at fire
    cases fire
    simp only [Tasks.Pool.resume,Tasks.Table.put,if_true,Option.some.injEq] at live
    cases live
    exact later
  | add go later =>
    obtain ⟨x,cell,range⟩ := valid.cell
    rw [go] at fire
    have eq := Tasks.State.running.inj ((EchoCounter.transition law.add cell).mp fire)
    subst t
    simp [EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put] at live
    cases live
    exact later x range
  | @locked _ n d hit one go later =>
    obtain ⟨rx,tx,inv⟩ := stats
    obtain ⟨x,y,ticks,_,_,_,_,update⟩ := Continuous.charged (Continuous.reached hit) inv.valid
    have old := inv.cell
    rw [← one] at old
    rw [go] at fire
    have eq := Tasks.State.running.inj ((Continuous.unique update hit old _).mp fire)
    subst t
    simp [Continuous.publish,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put] at live
    cases live
    exact later rx tx x y ticks inv.valid update
  | leave done =>
    rw [done] at fire
    cases fire
    simp [Tasks.Table.put] at live
  | signal bad _ =>
    rw [bad] at fire
    cases fire

def Kept (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) (r : Mutex.Table) :=
  ∀ i, 2 ≤ i → ∀ w, r.tasks.read i = some (.live 14 w) → Duty p worker m w

theorem Kept.resume (h : Kept p worker m r) (w : Mutex.Start) :
    Kept p worker m (r.resume 1 10 w) := by
  intro i pos q live
  exact h i pos q (by simpa [Tasks.Pool.resume,Tasks.Table.put,show i ≠ 1 by omega] using live)

theorem Kept.notice (h : Kept p worker m r) (i : Nat) :
    Kept p worker m (Signal.done r i) := by
  intro n pos q live
  by_cases same : n = i
  · simp [Signal.done,Tasks.Table.put,same] at live
  exact h n pos q (by simpa [Signal.done,Tasks.Table.put,same] using live)

theorem Kept.fire (h : Kept p worker m r) (law : PoolCounter.Law m)
    (rules : Duration.ListenerRules p worker m)
    (paid : Signal.Paid p worker r xs) (stats : GoodStats r) (valid : PoolCounter.Valid r)
    (live : r.tasks.read i = some (.live tag w))
    (fire : Tasks.Fire m r i tag (m.dispatch w) (.running t))
    (spawn : i = 1 → ∀ c, Rounds.Born p w c → Duration.Fresh p c →
       t.tasks.read r.tasks.next = some (.live 14 c) →
      Duty p worker m c) : Kept p worker m t := by
  obtain ⟨_,lt,_,workerTag⟩ := paid.rows.active live
  have changed := Rounds.mutation (rules.birth w).2 lt fire
  intro j pos q found
  by_cases same : j = i
  · subst j
    cases workerTag (by omega)
    exact (h i pos w live).carry law stats valid fire found
  by_cases birth : j = r.tasks.next
  · subst j
    rcases changed.next with ⟨_,eq⟩ | ⟨growth,c,_,launched,born,slot⟩
    · exact h _ pos q (eq.symm.trans found)
    have parent : i = 1 := by
      by_cases away : i = 1
      · exact away
      have active := (paid.rows.active live).1
      cases workerTag away
      have no := (paid.issued i (by omega) lt).localTurn rules live
      have same := (Rounds.workerFrame no fire).1
      omega
    have fresh := (rules.birth w).1
    rw [launched] at fresh
    cases Option.some.inj (slot.symm.trans found)
    exact spawn parent _ born fresh slot
  exact h j pos q ((changed.kept j same birth).symm.trans found)

#print axioms Duty.carry
#print axioms Kept.resume
#print axioms Kept.notice
#print axioms Kept.fire
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
