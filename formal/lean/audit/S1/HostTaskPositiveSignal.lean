import HostTaskPositiveAwake

/-! Classify all returns of the Windows no-deadline park. Any number
    of intervening scheduler ticks is allowed. No tick can convert this
    wait to a timeout, and no progress assumption forces a return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

def unbounded (m : Sync.Meta) : Prop :=
  m.wait = .park none ∨ m.wait = .woken .permit ∨ m.wait = .woken .cancelled

theorem tracked {s t : Sync.Meta} (h : Sync.Interrupts s t) (initial : s.wait = .park none) :
    unbounded t := by
  induction h with
  | refl => exact .inl initial
  | cancelTask _ ih =>
    rcases ih with h|h|h <;> simp [unbounded,Sync.cancel,h]
  | grant _ ih =>
    rcases ih with h|h|h <;> simp [unbounded,Sync.unpark,h]
  | tick _ _ ih =>
    rcases ih with h|h|h <;> simp [unbounded,Sync.expire,h]
  | release _ detach ih =>
    rcases ih with h|h|h <;> simp [Sync.detach,h] at detach <;> rw [← detach] <;>
      simp [unbounded]

theorem windows {s : Sync.Scheduler} {v : S1.Value} (os : s.platform = .linuxWindows)
    (ret : Sync.Returns s (.taskPark Sync.noDeadline) v) :
    v = .num .i64 0 ∨ v = .num .i64 (-125) := by
  cases ret with
  | immediate done =>
    simp only [Sync.run,os,ne_eq,not_true_eq_false,false_and,ite_false,ite_true] at done
    split at done <;> try split at done
    · cases done; exact .inr rfl
    · cases done; exact .inl rfl
    contradiction
  | resumed waiting steps ready =>
    have initial : (Sync.run s (.taskPark Sync.noDeadline)).1.current.wait = .park none := by
      simp only [Sync.run,ne_eq,not_true_eq_false,false_and,ite_false,ite_true] at waiting ⊢
      split at waiting <;> try contradiction
      split at waiting <;> try contradiction
      rename_i off none
      simp [off,none]
    have held := tracked steps initial
    unfold unbounded at held
    rw [ready] at held
    rw [os]
    rcases held with h|h|h
    · contradiction
    · cases h; exact .inl rfl
    · cases h; exact .inr rfl

theorem permits :
    (Sync.run mainScheduler (.taskPark Sync.noDeadline)).2 = .blocked ∧
      Sync.Returns mainScheduler (.taskPark Sync.noDeadline) (.num .i64 0) ∧
      Sync.Returns mainScheduler (.taskPark Sync.noDeadline) (.num .i64 (-125)) ∧
      Sync.Returns (Sync.run mainScheduler (.taskUnpark 1)).1
        (.taskPark Sync.noDeadline) (.num .i64 0) := by
  exact ⟨rfl,.resumed (why := .permit) rfl (.grant .refl) rfl,
    .resumed (why := .cancelled) rfl (.cancelTask .refl) rfl,.immediate rfl⟩

#print axioms tracked
#print axioms windows
theorem accepted {s : Sync.Scheduler} (os : s.platform = .linuxWindows)
    (ret : Sync.Returns s (.taskPark Sync.noDeadline) (.num .i64 x)) :
    number x .I64 = codes.ok ∨ number x .I64 = codes.cancelled := by
  rcases windows os ret with h|h
  · cases h; exact .inl rfl
  · cases h; exact .inr rfl

theorem Retried.returned {value : Raw.Full.Value} (h : Retried p b u value g) :
    ∃ x : Int, value = number x .I64 ∧
      Sync.Returns mainScheduler (.taskPark Sync.noDeadline) (.num .i64 x) := by
  rcases h.code with rfl|rfl
  · exact ⟨0,rfl,permits.2.1⟩
  · exact ⟨-125,rfl,permits.2.2.1⟩

#print axioms permits
#print axioms accepted
#print axioms Retried.returned

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
