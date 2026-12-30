import HostMixedShutdownWorkerCarry
import HostMixedShutdownJointContinuation

/-! Reduce all worker answers on arbitrarily interleaved replays to
    one local condition at actual grants. No condition is imposed
    on the child of a refused fork. -/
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

def Birth (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (j u : Signal.Joint) :=
  ∀ w, j.pool.tasks.read 1 = some (.live 10 w) →
    ∀ c, Rounds.Born p w c → Duration.Fresh p c →
      u.pool.tasks.read j.pool.tasks.next = some (.live 14 c) → Duty p worker m c

theorem Kept.event (h : Kept p worker m j.pool) (law : PoolCounter.Law m)
    (rules : Duration.ListenerRules p worker m)
    (paid : Signal.Paid p worker j.pool xs) (stats : GoodStats j.pool) (valid : PoolCounter.Valid j.pool)
    (ev : Signal.Event p worker d m j k u) (spawn : Birth p worker m j u) :
    Kept p worker m u.pool := by
  cases ev with
  | select same live free fire =>
    apply h.fire law rules paid stats valid live fire
    intro parent
    have type := (paid.rows.active live).2.2.1 parent
    subst_vars
    exact spawn _ live
  | signal notice =>
    rw [notice.after]
    exact h.notice _
  | park _ slept =>
    cases slept with
    | blocked => exact h
    | cancelled | early => exact h.resume _
  | wake => exact h.resume _

def Grants (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    ∀ now k t, step p level minimum slice worker m u now k = some t → Birth p worker m u t

def Answered (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    ∀ i tag w, 2 ≤ i → u.pool.tasks.read i = some (.live tag w) →
      Signal.Tree.answered p worker (clock level minimum slice u) m u i w = true

theorem Grants.after (grants : Grants p level minimum slice worker m j)
    (hit : replay p level minimum slice worker m j ks = some (u,added)) :
    Grants p level minimum slice worker m u :=
  fun _ _ _ rest => grants _ _ _ (replayJoined hit rest)

theorem Grants.answers (grants : Grants p level minimum slice worker m j)
    (origin : Signal.Origins p worker m) (law : PoolCounter.Law m)
    (rules : Duration.ListenerRules p worker m)
    (paid : Signal.Paid p worker j.pool xs) (stats : GoodStats j.pool) (valid : PoolCounter.Valid j.pool)
    (id : j.main.id = 1) (kept : Kept p worker m j.pool) :
    Answered p level minimum slice worker m j := by
  intro ks u added hit
  induction ks generalizing j xs added with
  | nil =>
    cases hit
    intro i tag w pos live
    have other : i ≠ 1 := by omega
    cases (paid.rows.active live).2.2.2 other
    exact (kept i pos w live).answered origin law stats valid id other live
  | cons pair ks ih =>
    obtain ⟨now,k⟩ := pair
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,first,_,cost,last,rfl,rfl⟩ := hit
    have ev := moved first origin
    have charged := (ev.paid rules paid).1
    have ident := (Signal.Tree.Finite.fields ev).2.trans id
    have next : PoolCounter.Valid t.pool := by
      obtain ⟨_,cell⟩ := valid
      exact ⟨_,countEvent ev law cell⟩
    have birth := grants [] j 0 rfl now k t first
    have after := kept.event law rules paid stats valid ev birth
    have one : replay p level minimum slice worker m j [(now,k)] =
        some (t,increments m j (route j now k)) := by simp [replay,first]
    exact ih (grants.after one) charged (stats.event law origin ev) next ident after cost last

#print axioms Kept.event
#print axioms Grants.after
#print axioms Grants.answers
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
