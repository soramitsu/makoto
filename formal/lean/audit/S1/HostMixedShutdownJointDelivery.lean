import HostMixedShutdownJointFirst

/-! In a successful replay from a parked listener, the first
    listener turn must consume a worker notification. The number of
    earlier turns is bounded by the remaining worker allowances. -/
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

open Signal.Tree.Finite (Delivered)
variable {s j u : Signal.Joint} {d : Raw.Budget} {n n₀ : Nat} {xs : List Nat}
    {ks ls : List Turn} {plan : List Signal.Choice}

theorem wakeIn (done : Delivered p worker d m j plan u) : Signal.Choice.wake ∈ plan := by
  obtain ⟨front,i,rest,_,_,eq,_,_,_,_,_,_,_,used⟩ := done
  obtain ⟨before,after,_,_,_,_,split,_⟩ := used
  rw [eq,split]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)))

theorem noWake (other : (ks.map Prod.snd).all background = true) :
    Signal.Choice.wake ∉ ks.map Prod.snd := by
  intro found
  have := List.all_eq_true.mp other _ found
  contradiction

def Delivery (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (xs : List Nat) (ks : List Turn)
    (u : Signal.Joint) (n : Nat) : Prop :=
  ∃ front rest now k before after paid more,
    ks = front ++ (now,k)::rest ∧ (front.map Prod.snd).all background = true ∧
    front.length + (xs.length - xs.count 1) ≤ (j.pool.tasks.next-2)*worker.steps ∧
    replay p level minimum slice worker m j front = some (before,paid) ∧
    route before now k = .wake ∧ step p level minimum slice worker m before now k = some after ∧
    Delivered p worker (clock level minimum slice before) m j (front.map Prod.snd ++ [.wake]) after ∧
    replay p level minimum slice worker m after rest = some (u,more) ∧ n = paid + more

theorem delivery (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (prior : Signal.Paid p worker j.pool xs)
    (hit : replay p level minimum slice worker m j ks = some (u,n))
    (wait : j.main.wait = .park none) (openAt : j.main.result = none)
    (closed : (j.pool.tasks.next-2)*worker.steps - (xs.length - xs.count 1) < ks.length ∨
      Cooperative.Active u.main) :
    Delivery p level minimum slice worker m j xs ks u n := by
  have required : (ks.map Prod.snd).all background ≠ true := by
    intro all
    rcases closed with long|active
    · have run := recorded origin hit
      have cap := run.gap law prior (run.workers all)
      omega
    have path := workersTrace all hit origin (clock level minimum slice j)
    exact noWake all (wakeIn (Signal.Tree.Finite.delivered path wait openAt (.inl active)))
  obtain ⟨front,rest,now,k,before,after,paid,more,split,all,seen,index,go,last,total⟩ :=
    firstListener hit required
  have run := recorded origin seen
  have bound := run.gap law prior (run.workers all)
  have path := turnTrace origin all seen go
  have notice := Signal.Tree.Finite.delivered path wait openAt
    (.inr (by simp [List.count_append,index]))
  have parent : route before now k = .wake := by
    have wake := (List.mem_append.mp (wakeIn notice)).resolve_left (noWake all)
    exact (List.mem_singleton.mp wake).symm
  rw [parent] at notice total
  simp only [increments,Nat.zero_add] at total
  exact ⟨front,rest,now,k,before,after,paid,more,split,all,bound,seen,parent,go,notice,last,total⟩

theorem within (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (only : Only s.pool v) (cursor : s.pool.tasks.next = 2)
    (start : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) s ls = some (j,n₀))
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j ks = some (u,n))
    (wait : j.main.wait = .park none) (openAt : j.main.result = none)
    (closed : Signal.Tree.Finite.allowance worker j (ls.map Prod.snd) ≤ ks.length ∨
      Cooperative.Active u.main) :
    Delivery p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j (ls.map slot) ks u n := by
  have prior := ((recorded installed start).paid (rules code entry)
    (initialPaid only cursor p worker)).1
  apply delivery installed (rules code entry) prior hit wait openAt
  rcases closed with long|active
  · left
    simp only [Signal.Tree.Finite.allowance,List.length_map,List.map_map] at long
    rw [List.nil_append,List.length_map]
    exact long
  exact .inr active

#print axioms wakeIn
#print axioms noWake
#print axioms delivery
#print axioms within
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
