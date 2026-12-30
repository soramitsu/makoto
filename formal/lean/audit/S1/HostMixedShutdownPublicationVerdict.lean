import HostMixedShutdownPublicationPrefix
import HostMixedShutdownJointBoundary

/-! Bound every replay at the original handoff. When both publications
    succeed, check the finite drain starting from the actual launch
    table. A refusal instead returns status 2, which is safe even
    though the zero-status cooperative checker correctly rejects it. -/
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

theorem finite {xs : List Nat} (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (paid : Signal.Paid p worker j.pool xs)
    (stop : Height p level minimum slice worker (model p req service level minimum slice worker) j n) :
    let m := model p req service level minimum slice worker
    complete p level minimum slice worker m n j = true ↔
      AllReady p level minimum slice worker m j := by
  intro m
  have law : Duration.ListenerRules p worker m := rules code entry
  rw [exactBound installed law paid]
  exact ⟨fun all ks u a hit => (all ks u a hit).2,
    fun ready ks u a hit => ⟨stop _ _ _ hit,ready _ _ _ hit⟩⟩

def Verdict (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget)
    (v : Mutex.Start) (job : Constructor.Request) (body : Raw.Block) (fd : Int) (cap : Nat) : Prop :=
  let m := model p req service level minimum slice worker
  let start := Signal.fresh v
  let safe := Runtime p req (serving p service level minimum slice worker .resuming) (.handoff v)
  if granted req service v then
    ∀ n, Passage.enough fd cap n 0 v.data.host.tape = true →
      let launch := idle (Counter.launch v job body)
      let turns := 5*n+2
      let d := Drain.depth worker turns
      Passage.ByTurn p level minimum slice worker m start (6+turns) ∧
      Height p level minimum slice worker m start (6+d) ∧
      ¬ Infinite p level minimum slice worker m start ∧
      (complete p level minimum slice worker m (6+d) start = true ↔
        complete p level minimum slice worker m d launch = true) ∧
      (complete p level minimum slice worker m d launch = true ↔
        AllReady p level minimum slice worker m start) ∧
      (complete p level minimum slice worker m d launch = true →
        (safe ↔ Projection.Boundary p level minimum slice worker m launch))
  else
    safe ∧ Tasks.Reachable m (.running (freshTable v)) (.exit (number 2 .U8)) ∧
      ¬ AllReady p level minimum slice worker m start ∧
      Height p level minimum slice worker m start (cutoff req service v+1) ∧
      ¬ Infinite p level minimum slice worker m start

theorem Prefix.verdict (h : Prefix p req service level minimum slice worker v job body fd cap)
    (ok : Passage.checked p worker slice = true) :
    Verdict p req service level minimum slice worker v job body fd cap := by
  let m := model p req service level minimum slice worker
  have path := h.path
  unfold Verdict
  cases yes : granted req service v with
  | false =>
    simp only [yes,Bool.false_eq_true,if_false] at path ⊢
    obtain ⟨exit,bad,stop⟩ := path.result (level := level) (minimum := minimum)
      (slice := slice) installed
    refine ⟨h.runtime.mpr ?_,exit,bad,stop,stop.stops⟩
    intro one two
    exact False.elim (Bool.noConfusion (yes.symm.trans (Bool.and_eq_true_iff.mpr ⟨one,two⟩)))
  | true =>
    simp only [yes,if_true] at path ⊢
    intro n enough
    let launch := idle (Counter.launch v job body)
    let turns := 5*n+2
    let d := Drain.depth worker turns
    simp only [Passage.checked,Bool.and_eq_true,decide_eq_true_eq] at ok
    have code := ok.1.2
    have entry := ok.2
    have wide : 4 ≤ slice := Nat.le_trans (by decide : 4 ≤ 14) ok.1.1.2
    have prior : Signal.Paid p worker launch.pool [] := Passage.paid _ _ _
    have live : launch.pool.tasks.read 1 = some (.live 10 (Counter.parentAt v job body)) := rfl
    have valid : PoolCounter.Valid launch.pool := ⟨0,PoolCounter.initial _ _ _⟩
    have bound := (h.route n enough).byTurn code entry wide prior (by rfl) valid live
    have stop : Height p level minimum slice worker m launch d := by
      have small := bound.height code entry wide prior
      have size : launch.pool.tasks.next = 2 := rfl
      simpa [Passage.depth,size,Drain.depth,d] using small
    have full := path.height installed (by unfold d Drain.depth;omega) stop
    have fresh := finite code entry (Signal.initial p worker v) full
    have reduced := finite code entry prior stop
    have equiv : AllReady p level minimum slice worker m (Signal.fresh v) ↔
        AllReady p level minimum slice worker m launch := path.all installed
    refine ⟨path.byTurn installed bound,full,full.stops,fresh.trans (equiv.trans reduced.symm),
      reduced.trans equiv.symm,?_⟩
    intro pass
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp yes
    refine h.runtime.trans (Iff.trans ?_ (Projection.exactSafety installed
      ⟨rfl,rfl,rfl⟩ (reduced.mp pass)))
    exact ⟨fun safe => safe one two,fun safe _ _ => safe⟩

#print axioms finite
#print axioms Prefix.verdict
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
