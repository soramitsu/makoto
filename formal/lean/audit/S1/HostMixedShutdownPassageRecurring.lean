import HostMixedShutdownPassagePublished

/-! The poll horizon can be enlarged. For a positive finite cap,
    infinitely many usable replies suffice even if the gaps between
    them have no uniform bound. A refusal can consume a second reply. -/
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

theorem later {r : Nat} (h : enough fd cap n total rs = true) (le : n ≤ r) :
    enough fd cap r total rs = true := by
  induction n generalizing r total rs with
  | zero =>
    cases r with
    | zero => exact h
    | succ r =>
      rw [enough,decide_eq_true_eq] at h
      rw [enough,if_pos h]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [enough] at h ⊢
      split at h
      · rename_i done
        rw [if_pos done]
      rename_i go
      rw [if_neg go]
      split at h
      · rename_i miss
        rw [if_pos miss]
        exact ih h (by omega)
      rename_i hit
      rw [if_neg hit,Bool.and_eq_true]
      rw [Bool.and_eq_true] at h
      exact ⟨ih h.1 (by omega),ih h.2 (by omega)⟩

def skip : Nat → Machine.Tape emptyObs → Machine.Tape emptyObs
  | 0,t => t
  | n+1,t => skip n (Machine.tail t)

def Recurring (fd : Int) (rs : Machine.Tape emptyObs) :=
  ∀ i, ∃ j, 0 ≤ EchoParent.status (skip j (skip i rs)) (EchoParent.acceptSite fd)

theorem Recurring.next (h : Recurring fd rs) : Recurring fd (Machine.tail rs) :=
  fun i => h (i+1)

theorem consume (capOK : 0 < cap) (small : cap ≤ EchoCounter.ceiling)
    (freq : Recurring fd rs) (rem : cap ≤ total+n) :
    ∃ r, enough fd cap r total rs = true := by
  induction n generalizing total rs with
  | zero => exact ⟨0,by simp only [enough,decide_eq_true_eq];exact ⟨capOK,rem⟩⟩
  | succ n ih =>
    obtain ⟨j,reply⟩ := freq 0
    change 0 ≤ EchoParent.status (skip j rs) (EchoParent.acceptSite fd) at reply
    induction j generalizing rs with
    | _ =>
      by_cases done : cap ≤ total
      · exact ⟨0,by simp only [enough,decide_eq_true_eq];exact ⟨capOK,done⟩⟩
      have go : ¬ (0 < cap ∧ cap ≤ total) := fun h => done h.2
      by_cases miss : EchoParent.status rs (EchoParent.acceptSite fd) < 0
      · first
        | exact False.elim (Int.not_lt_of_ge reply miss)
        | rename_i j next
          obtain ⟨r,ok⟩ := next freq.next reply
          exact ⟨r+1,by rw [enough,if_neg go,if_pos miss,ok]⟩
      have lt : total < EchoCounter.ceiling := by omega
      have bound : cap ≤ EchoCounter.increment total + n := by
        rw [EchoCounter.increment,if_pos lt]; omega
      obtain ⟨a,left⟩ := ih freq.next bound
      obtain ⟨b,right⟩ := ih freq.next.next bound
      exact ⟨max a b + 1,by rw [enough,if_neg go,if_neg miss,
        later left (Nat.le_max_left a b),later right (Nat.le_max_right a b)];rfl⟩

#print axioms later
#print axioms Recurring.next
#print axioms consume
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
