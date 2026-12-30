import HostTypedExitAction

/-! Success requires the two completed publications. No nonempty
    worker population is required to read the current cell contents. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace ExitFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


open Offset.Alone
open Passage.Frontier.ListenerSteps (initialCell)
open SharedFrames (actualDriver Reading)
variable {req : HostBox.Request emptyObs} {s : Mutex.Table} {bs : List UInt8}

theorem arrived (origin : Signal.Origins p worker m)
    (setup : Publication.Chain p worker m r n s)
    (run : Tasks.Reachable (actualDriver p level minimum slice worker m) (.running r)
      (.running t)) (parent : t.tasks.read 1 = some (.live 10 q))
    (success : m.dispatch q = .ret (number 0 .U8)) :
    Tasks.Reachable (actualDriver p level minimum slice worker m) (.running s)
      (.running t) := by
  induction setup with
  | done => exact run
  | more head _ ih =>
    rcases SharedFrames.pass origin head run with eq | tail
    · cases eq
      obtain ⟨v,one,_,select⟩ := head
      cases one.1.symm.trans parent
      have ran := Signal.selected origin (select false)
      rw [success] at ran
      cases ran with
      | finish h => exact (h rfl).elim
    exact ih tail

theorem blocked (origin : Signal.Origins p worker m)
    (setup : Publication.Refused p worker m r n)
    (run : Tasks.Reachable (actualDriver p level minimum slice worker m) (.running r)
      (.running t)) (parent : t.tasks.read 1 = some (.live 10 q))
    (success : m.dispatch q = .ret (number 0 .U8)) : False := by
  obtain ⟨s,first,⟨v,one,away,done⟩⟩ := setup
  have tail := arrived origin first run parent success
  have forced : ∀ u, Tasks.Reachable (actualDriver p level minimum slice worker m)
      (.running s) (.running u) → u = s := by
    intro u path
    generalize eq : Tasks.State.running u = out at path
    induction path generalizing u with
    | refl => cases eq; rfl
    | step _ turn ih =>
      cases eq
      cases turn with
      | schedule live go =>
        cases ih _ rfl
        have ran := SharedFrames.unparked (level := level) (minimum := minimum) (slice := slice)
          (m := m) (worker := worker) one away (.schedule live go)
        rw [done] at ran
        cases ran with
        | finish h => exact (h rfl).elim
  cases forced _ tail
  cases one.1.symm.trans parent
  exact (show number 2 .U8 ≠ number 0 .U8 by decide)
    (Tasks.Action.ret.inj (done.symm.trans success))

theorem published {body : Raw.Block} {job : Constructor.Request} {fd : Int} {cap : Nat}
    (setup : Publication.Prefix p req service level minimum slice worker v job body fd cap)
    (cell : job.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (run : Tasks.Reachable
      (Workers.Frames.system p service level minimum slice worker req.budget req.oracle)
      (Tasks.initial 10 v) (.running t)) (parent : t.tasks.read 1 = some (.live 10 q))
    (success : (Workers.Frames.system p service level minimum slice worker req.budget
      req.oracle).dispatch q = .ret (number 0 .U8)) :
    ∃ rx tx n, Reading t.cells rx tx n := by
  have first := setup.path
  dsimp only at first
  have ok := interrupt success
  split at first
  · have tail := arrived (level := level) (minimum := minimum) (slice := slice)
      installed first run parent ok
    obtain ⟨x,y,n,now,_⟩ := SharedFrames.grows installed PoolCounter.resuming
      tail _ _ _ (SharedFrames.launch (v := v) (body := body) cell)
    exact ⟨x,y,n,now⟩
  exact (blocked (level := level) (minimum := minimum) (slice := slice)
    installed first run parent ok).elim

#print axioms arrived
#print axioms blocked
#print axioms published
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
