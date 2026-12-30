import HostMixedSoloChecks

/-! A reachable failing interval on a single tape suffices to reject
    this driver for the decoded program. No conclusion about a
    different implementation of cooperation follows. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous.Duration
open Listener.Segments (ByList)
open Mutex.Accept.Continuous.Signal (Origins combinedOrigin)
variable {pick : Profiles.Policy} {minimum extra : Nat} {worker : Raw.Budget}
    {a : HostReserve.VC.Input} {prior : Drivers}

variable {rs : Machine.Tape emptyObs} {ds : List (Nat × Bool)}
    {s : Mutex.Table} {w : Mutex.Start}

def TreeCases (bs : List UInt8) (p : Schema.Program) (base : Drivers) (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ (rs : Machine.Tape emptyObs) o,
    let req := actual a o rs
    finiteResult p req (base emptyObs a) worker (Dispatch.read bs req)

theorem treeInputs (ok : echo bs = some p) (ready : check p = true)
    (code : Mutex.Accept.Continuous.Duration.layout p = true) (entry : clearEntry p = true)
    (minimum extra : Nat) (pick : Profiles.Policy) (worker : Raw.Budget) (prior : Drivers) :
    let base := continued pick p minimum extra worker prior
    Certified bs p (relative base) ↔ TreeCases bs p base worker ∧ OtherCases bs p prior := by
  intro base
  refine (splitInputs ok ready code entry minimum extra pick worker prior).trans ?_
  refine and_congr ?_ Iff.rfl
  have iff (x) (h : Awake x) (rs : Machine.Tape emptyObs) (o : Heap.Oracle) :
      let req := actual x o rs
      let out := Dispatch.read bs req
      checkResult p req (base emptyObs x) worker out ↔
        finiteResult p req (base emptyObs x) worker out :=
    (atInput code entry (a := x) ⟨h.1,h.2.1⟩ rs _).symm.trans
      (finiteInput code entry (a := x) ⟨h.1,h.2.1⟩ rs _)
  exact ⟨fun v x h z tape oracle => (iff x h tape oracle).mp (v x h z tape oracle),
    fun v x h z tape oracle => (iff x h tape oracle).mpr (v x h z tape oracle)⟩

theorem rejectedDriver (ok : echo bs = some p) (ready : check p = true)
    (active : Awake a) (zero : a.next = 0) (same : Profiles.selected pick a = o)
    (hit : Listener.Configured.replay bs (actual a o rs) minimum (extra+1) worker ds =
      some (p,w,s))
    (bad : Listener.Segments.test p worker
      (Listener.Configured.activeAt p (actual a o rs) minimum (extra+1) worker) n s = false) :
    ¬ Certified bs p (relative (continued pick p minimum extra worker prior)) := by
  intro cert
  obtain ⟨decoded,id,start,_⟩ := Listener.Segments.fromBytes hit
  have yes := (absolute ok ready _).mp cert a active zero emptyObs rs o
  simp only [Dispatch.read,EchoLock.decodeExact,decoded,start,Runtime,id] at yes
  have eq := sameMachine (p := p) (minimum := minimum) (extra := extra) (worker := worker)
    (prior := prior) (rs := rs) ⟨active.1,active.2.1⟩ same
  change Safe (Constructor.machine p (actual a o rs).budget o
    (continued pick p minimum extra worker prior emptyObs a)) (Tasks.initial 10 w) at yes
  rw [eq] at yes
  exact Listener.Segments.failsFromEntry hit bad yes


#print axioms treeInputs
#print axioms rejectedDriver
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
