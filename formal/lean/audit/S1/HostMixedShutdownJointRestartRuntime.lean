import HostMixedShutdownJointRestartPrefix

/-! Safety and progress at the original Runtime judgment require a
    single prefix proof at handoff and source invariants at the first
    park site. They require no readiness checks at synthetic restarts.
    The task driver still accepts both possible external replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

theorem Front.original (front : Front p worker m v j) (origin : Signal.Origins p worker m) :
    Original p level minimum slice worker m v j ∧ Cooperative.Active j.main ∧ j.main.id = 1 := by
  induction front with
  | start => exact ⟨⟨[],0,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  | @turn j u i yes _ _ hit ih =>
    rw [(Signal.ordinary origin hit).1]
    exact ⟨ih.1.extend (k := .select i yes) hit,ih.2⟩
  | @post j u i _ _ hit ih =>
    refine ⟨ih.1.extend (k := .signal i) hit,?_⟩
    obtain ⟨⟨on,free,no⟩,main⟩ := ih.2
    simp [(Signal.signalled hit).wake,Cooperative.unpark,on,no,free,main,Cooperative.Active]

def Test (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  match Dispatch.start p req with
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff v =>
    let m := Projection.model p req service minimum slice worker
    First p worker m v ∧ ∀ n, before p req.budget.depth minimum slice worker m n (Signal.fresh v) = true

theorem runtime (read : Raw.decodeAll bs = some p) (id : req.fid = 10)
    (wide : 4 ≤ slice) (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (ok : Test p req service minimum slice worker) :
    Runtime p req (serviceAt p service req.budget.depth minimum slice worker)
      (Dispatch.read bs req) := by
  simp only [Dispatch.read,EchoLock.decodeExact,read]
  unfold Test at ok
  cases result : Dispatch.start p req with
  | ordinary answer =>
    rw [result] at ok
    cases answer <;> exact ok
  | handoff q =>
    rw [result] at ok
    obtain ⟨first,checks⟩ := ok
    rw [Runtime,id]
    simp only [serviceAt,through]
    exact safety wide code entry (first.reached wide code entry)
      ((unbounded installed (rules code entry) (Signal.initial p worker q)).mp checks)

theorem oneDepth (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (first : First p worker system v)
    (ok : complete p level minimum slice worker system n (Signal.fresh v) = true) :
    Offset.Alone.Safe (driver p level minimum slice worker system) (Tasks.initial 10 v) := by
  have all := ((installedDepth code entry).mp ⟨n,ok⟩).1
  exact safety wide code entry (first.reached wide code entry) all

#print axioms Front.original
#print axioms runtime
#print axioms oneDepth
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
