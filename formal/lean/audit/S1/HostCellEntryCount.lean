import HostCellEntryLength
import HostCellEntryRelease

/-! Relate the length computed by the release checker to the
    unmodified sequence of ordinary steps. Scheduler steps cannot
    be mistaken for extra interpreter fuel. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open Mutex.Accept
open Mutex.Accept.Joined (Fixed Finishes)
open HostReserve.VC.Package.Echo.Parent (emptyObs root)

variable {rest after : Driver obs} {j : Nat} {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}

variable {chain : Mutex.Chain} {tape : Race.Tape} {r : Mutex.Table} {x : Choices.State}
    {m : Mutex.Machine}

open Mutex.Accept.Nested.After.Minimum

variable {s₀ u : Joined.World} {z : Joined.Ctrl} {y : Choices.State}

theorem noReturn {X : Type} {step : X → X → Prop} {a b : X}
    (endAt : Finishes step b n a) (loopPath : Joined.Path step a k a) : k = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨_,less⟩ := Joined.residual endAt loopPath
    by_cases zero : k = 0
    · exact zero
    · exact ih (n-k) (by omega) less

theorem exactCount (full : Fixed (Joined.Step p f o tape) n (.core c s₀) (.jobs x))
    (live : Live Raw.machine (Mutex.generic o) p f root.budget k c s₀ z u)
    (room : z.ticks < root.budget.steps) (last : Joined.next p f o z u = .jobs x)
    (stops : Finishes (Joined.Step p f o tape) (.jobs y) j (.jobs x)) :
    k + 1 = n := by
  induction live generalizing n with
  | here =>
    cases full with
    | go only suffix =>
      have eq := (only _).mp .core
      rw [last] at eq
      rw [← eq] at suffix
      rw [noReturn stops suffix.path]
  | @more j c z s t d go later ih =>
    cases full with
    | go only suffix =>
      have eq := (only _).mp .core
      have time := (Joined.ordinary later room tape).1
      have early := Nat.lt_of_le_of_lt (Sequence.later _) time
      have free : spent Raw.machine root.budget c = false := by unfold spent; split <;> simp [early]
      obtain ⟨data,shape,status,blank⟩ := go
      simp [Joined.next,free,data,shape,status,blank] at eq
      rw [← eq] at suffix
      exact congrArg Nat.succ (ih suffix room last)

#print axioms noReturn
#print axioms exactCount

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
