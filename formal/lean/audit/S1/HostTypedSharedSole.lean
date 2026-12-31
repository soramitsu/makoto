import HostTypedSharedUpdate

/-! The startup transcript describes deterministic setup before a
    worker can exist. Relate both grant choices in it to unrestricted
    task firings, including every oracle for a reached lock call. -/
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
namespace SharedFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


open Offset.Alone
variable {s : Mutex.Table}
abbrev actualDriver (p : Schema.Program) (level minimum slice : Nat)
    (worker : Raw.Budget) (m : Mutex.Machine) :=
  Interrupt.driver p level minimum slice worker m

theorem chosen (origin : Signal.Origins p worker m)
    (select : ∀ g, Signal.select p worker m r 1 10 v g = some s)
    (ran : Tasks.Fire m r 1 10 (m.dispatch v) (.running t)) : t = s := by
  have prior := Signal.selected origin (select false)
  have src := origin v
  obtain ⟨choice,_,via⟩ := Tasks.Selection.complete ran
  have other := select choice.grant
  generalize hit : m.dispatch v = op at src ran prior via
  rw [Signal.select,hit] at other
  cases op <;> try exact Option.some.inj (via.symm.trans other)
  case host => contradiction
  case withLock =>
    obtain ⟨_,_,_,_,_,rfl,_⟩ := src
    cases ran with
    | withLock old go =>
      cases prior with
      | withLock before paid =>
        cases old.symm.trans before
        simp only [Continuous.call] at go paid
        cases go.symm.trans paid
        rfl

theorem unparked (one : Only r v) (away : Again.atPC v ≠ 72)
    (hit : Tasks.Step (actualDriver p level minimum slice worker m) (.running r) (.running t)) :
    Tasks.Fire m r 1 10 (m.dispatch v) (.running t) := by
  have go := one.schedule.mp hit
  have no : Listener.Positive.park p (Listener.Configured.time level minimum slice v) v = none := by
    cases ok : Listener.Positive.park p (Listener.Configured.time level minimum slice v) v with
    | none => rfl
    | some _ => exact False.elim (away (Interrupt.selected ok).2.1)
  simp only [actualDriver,Interrupt.driver,Interrupt.action,no,Option.isSome_none,
    Bool.false_eq_true,ite_false] at go
  rcases Signal.checked p worker m v with same | ⟨_,done,_⟩
  · rw [show Signal.action p worker v (m.dispatch v) = m.dispatch v from same] at go
    exact Growth.transfer (m := actualDriver p level minimum slice worker m) rfl go
  rw [show Signal.action p worker v (m.dispatch v) = .ret Raw.Full.unit from done] at go
  cases go with
  | finish h => exact (h rfl).elim

theorem pass (origin : Signal.Origins p worker m) (head : Publication.Sole p worker m r (some s))
    (run : Tasks.Reachable (actualDriver p level minimum slice worker m) (.running r)
      (.running t)) :
    r = t ∨ Tasks.Reachable (actualDriver p level minimum slice worker m) (.running s)
      (.running t) := by
  obtain ⟨v,one,away,select⟩ := head
  generalize eq : Tasks.State.running t = out at run
  induction run generalizing t with
  | refl => cases eq; exact .inl rfl
  | step _ turn ih =>
    cases eq
    cases turn with
    | schedule live go =>
      rcases ih rfl with h | path
      · cases h
        have same := chosen origin select
          (unparked (level := level) (minimum := minimum) (slice := slice) one away
            (.schedule live go))
        cases same
        exact .inr .refl
      exact .inr (.step path (.schedule live go))

theorem chain (origin : Signal.Origins p worker m) (setup : Publication.Chain p worker m r n s)
    (run : Tasks.Reachable (actualDriver p level minimum slice worker m) (.running r)
      (.running t)) :
    (∃ v, Only t v) ∨ Tasks.Reachable (actualDriver p level minimum slice worker m)
      (.running s) (.running t) := by
  induction setup with
  | done => exact .inr run
  | more head _ ih =>
    rcases pass origin head run with eq | tail
    · cases eq
      obtain ⟨v,one,_⟩ := head
      exact .inl ⟨v,one⟩
    exact ih tail

theorem refused (origin : Signal.Origins p worker m) (setup : Publication.Refused p worker m r n)
    (run : Tasks.Reachable (actualDriver p level minimum slice worker m) (.running r)
      (.running t)) : ∃ v, Only t v := by
  obtain ⟨s,first,⟨v,one,away,done⟩⟩ := setup
  rcases chain origin first run with ok | tail
  · exact ok
  have forced : t = s := by
    clear run
    generalize eq : Tasks.State.running t = out at tail
    induction tail generalizing t with
    | refl => cases eq; rfl
    | step _ turn ih =>
      cases eq
      cases turn with
      | schedule live go =>
        cases ih rfl
        have ran := unparked (level := level) (minimum := minimum) (slice := slice)
          (m := m) (worker := worker) one away (.schedule live go)
        rw [done] at ran
        cases ran with
        | finish h => exact (h rfl).elim
  exact ⟨v,forced.symm ▸ one⟩

#print axioms chosen
#print axioms unparked
#print axioms pass
#print axioms chain
#print axioms refused
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
