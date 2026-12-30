import HostMixedShutdownPassageRecurring

/-! A single pass over the tape gives a sufficient horizon without
    branching over all worker grants. Count potential failed accepts,
    including replies that might be skipped by a close. -/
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

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {rs : Machine.Tape emptyObs}

def failures (fd : Int) : Nat → Machine.Tape emptyObs → Nat
  | 0,_ => 0
  | i+1,tape =>
    (if EchoParent.status tape (EchoParent.acceptSite fd) < 0 then 1 else 0) +
      failures fd i (Machine.tail tape)

theorem failuresStep (fd : Int) (n : Nat) (rs : Machine.Tape emptyObs) :
    failures fd n rs ≤ failures fd (n+1) rs := by
  induction n generalizing rs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [failures]
    exact Nat.add_le_add_left (ih _) _

def sufficient (fd : Int) (cap n total : Nat) (rs : Machine.Tape emptyObs) :=
  decide (0 < cap ∧ cap ≤ EchoCounter.ceiling ∧
    cap + failures fd (2*n) rs ≤ total+n)

theorem enoughOfCount (yes : sufficient fd cap n total rs = true) :
    enough fd cap n total rs = true := by
  rw [sufficient,decide_eq_true_eq] at yes
  induction n generalizing total rs with
  | zero =>
    rw [enough,decide_eq_true_eq]
    exact ⟨yes.1,by omega⟩
  | succ n ih =>
    obtain ⟨positive,small,room⟩ := yes
    rw [enough]
    by_cases done : 0 < cap ∧ cap ≤ total
    · rw [if_pos done]
    rw [if_neg done]
    rw [Nat.mul_succ,failures] at room
    have once := failuresStep fd (2*n) (Machine.tail rs)
    split
    · rename_i miss
      rw [if_pos miss] at room
      exact ih ⟨positive,small,by omega⟩
    rename_i hit
    rw [if_neg hit] at room
    have lt : total < EchoCounter.ceiling := by omega
    rw [EchoCounter.increment,if_pos lt,Bool.and_eq_true]
    refine ⟨ih ⟨positive,small,by omega⟩,ih ⟨positive,small,?_⟩⟩
    rw [failures] at room
    omega

#print axioms failuresStep
#print axioms enoughOfCount
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
