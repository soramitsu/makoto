import HostMixedShutdownPublicationSelect

/-! Keep the actual initial program and clocks when moving across
    forced listener turns. A shorter replay cannot hide a failure
    because every intermediate runnable state has a checked step. -/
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

namespace Publication
open Mutex.Accept
open Passage (parkPC retryPC)
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {cap total n added now : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {a : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {s t r₀ : Mutex.Table} {d : Raw.Budget}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

inductive Chain (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) :
    Mutex.Table → Nat → Mutex.Table → Prop where
  | done (s : Mutex.Table) : Chain p worker m s 0 s
  | more {s t r : Mutex.Table} {n : Nat}
      (head : Sole p worker m s (some t)) (tail : Chain p worker m t n r) :
      Chain p worker m s (n+1) r

theorem Chain.append {a b : Nat} (h : Chain p worker m s a t) (hs : Chain p worker m t b r₀) :
    Chain p worker m s (a+b) r₀ := by
  induction h with
  | done => simpa using hs
  | more head tail ih =>
    rw [Nat.succ_add]
    exact .more head (ih hs)

theorem Chain.steps {z : PoolState emptyObs} (h : Chain p worker m s n t)
    (law : Signal.Origins p worker m) (prior : Tasks.Reachable m z (.running s)) :
    Tasks.Reachable m z (.running t) := by
  induction h with
  | done => exact prior
  | more head tail ih =>
    obtain ⟨v,one,_,go⟩ := head
    exact ih (.step prior (.schedule one.1 (Signal.selected law (go false))))

theorem Chain.replay (h : Chain p worker m s n t) (law : Signal.Origins p worker m)
    (level minimum slice : Nat) :
    ∃ added, Joint.replay p level minimum slice worker m (idle s)
      (List.replicate n (0,.select 1 false)) = some (idle t,added) := by
  induction h with
  | done => exact ⟨0,rfl⟩
  | @more s u t n head tail ih =>
    obtain ⟨a,rest⟩ := ih
    have picked : Signal.step p worker (clock level minimum slice (idle s)) m (idle s)
        (.select 1 false) = some (idle u) := head.moves false
    have take : step p level minimum slice worker m (idle s) 0 (.select 1 false) =
        some (idle u) := by
      rw [step,routeSame law picked]
      exact picked
    refine ⟨increments m (idle s) (route (idle s) 0 (.select 1 false)) + a,?_⟩
    simp only [List.replicate_succ,Joint.replay,take,Option.bind_eq_bind,Option.bind_some,rest]
    rfl

theorem Chain.all (h : Chain p worker m s n t) (law : Signal.Origins p worker m) :
    AllReady p level minimum slice worker m (idle s) ↔
      AllReady p level minimum slice worker m (idle t) := by
  constructor
  · obtain ⟨_,path⟩ := h.replay law level minimum slice
    exact fun ok => ok.suffix path
  induction h with
  | done => exact id
  | more head tail ih =>
    intro ok ks u a hit
    cases ks with
    | nil => cases hit;exact head.ready
    | cons pair ks =>
      obtain ⟨now,k⟩ := pair
      simp only [Joint.replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨v,first,_,cost,last,rfl,rfl⟩ := hit
      obtain ⟨_,same,rfl,_⟩ := head.only law first
      cases same
      exact ih ok _ _ _ last

theorem Chain.height {a : Nat} (h : Chain p worker m s n t) (law : Signal.Origins p worker m)
    (pos : 0 < a) (stop : Height p level minimum slice worker m (idle t) a) :
    Height p level minimum slice worker m (idle s) (n+a) := by
  induction h with
  | done => simpa using stop
  | more head tail ih =>
    intro ks u added hit
    cases ks with
    | nil => simp;omega
    | cons pair ks =>
      obtain ⟨now,k⟩ := pair
      simp only [Joint.replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨v,first,_,cost,last,rfl,rfl⟩ := hit
      obtain ⟨_,same,rfl,_⟩ := head.only law first
      cases same
      rw [List.length_cons,Nat.succ_add]
      exact Nat.succ_lt_succ (ih stop _ _ _ last)

#print axioms Chain.append
#print axioms Chain.steps
#print axioms Chain.replay
#print axioms Chain.all
#print axioms Chain.height
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
