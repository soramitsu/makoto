import HostMixedShutdownPool
import HostWorkerSignalTrace

/-! Select the parent through the cooperative scheduler at the no-deadline park. All steps belong to the original joint semantics with the current clock. -/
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

def clock (level minimum slice : Nat) (j : Signal.Joint) : Raw.Budget :=
  match j.pool.tasks.read 1 with
  | some (.live 10 v) => time level minimum slice v
  | _ => ⟨minimum,level⟩

def route (j : Signal.Joint) (now : Nat) : Signal.Choice → Signal.Choice
  | .select 1 grant =>
    match j.pool.tasks.read 1 with
    | some (.live 10 v) =>
      if Again.atPC v = 72 then
        if j.main.wake.isSome then .wake else .park now
      else .select 1 grant
    | _ => .select 1 grant
  | choice => choice

def step (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (now : Nat) (k : Signal.Choice) :=
  Signal.step p worker (clock level minimum slice j) m j (route j now k)

theorem atPark (live : j.pool.tasks.read 1 = some (.live 10 v)) (site : Again.atPC v = 72)
    (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine)
    (now : Nat) (yes : Bool) :
    step p level minimum slice worker m j now (.select 1 yes) =
      if j.main.wake.isSome then Signal.resume p (time level minimum slice v) j
      else Signal.sleep p (time level minimum slice v) j now := by
  simp only [step,route,live,site,if_true,clock]
  split <;> rfl

theorem moved (hit : step p level minimum slice worker m j now k = some u)
    (law : Signal.Origins p worker m) :
    Signal.Event p worker (clock level minimum slice j) m j (route j now k) u :=
  Signal.taken law hit

theorem ordinary (hit : Signal.step p worker b m j k = some u) (now : Nat) :
    route j now k = k := by
  cases k with
  | select i grant =>
    by_cases eq : i = 1
    · subst i
      change Signal.turn p worker m j 1 grant = some u at hit
      unfold Signal.turn at hit
      split at hit <;> try contradiction
      rename_i tag q live
      obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp hit
      have on := (Calls.guarded ..).mp ok
      simp only [Signal.available,beq_self_eq_true,ite_true,Bool.and_eq_true,bne_iff_ne] at on
      by_cases parent : tag = 10
      · subst tag
        simp [route,live,Again.atPC,on.2]
      simp [route,live,parent]
    simp [route,eq]
  | _ => rfl

theorem exactSteps (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j u : Signal.Joint) (now : Nat) :
    (∃ k, step p level minimum slice worker m j now k = some u) ↔
      ∃ k, Signal.step p worker (clock level minimum slice j) m j k = some u := by
  constructor
  · rintro ⟨k,hit⟩
    exact ⟨route j now k,hit⟩
  rintro ⟨k,hit⟩
  exact ⟨k,by rw [step,ordinary hit]; exact hit⟩

theorem blocked (live : j.pool.tasks.read 1 = some (.live 10 v)) (site : Again.atPC v = 72)
    (wait : j.main.wait = .park none) :
    step p level minimum slice worker m j now (.select 1 yes) = none := by
  have off := Signal.blocked (p := p) (b := worker) (base := m) (yes := yes) (now := now)
    (budget := time level minimum slice v) wait
  rw [atPark live site,off.2.1,off.2.2]
  split <;> rfl

#print axioms atPark
#print axioms moved
#print axioms exactSteps
#print axioms blocked
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
