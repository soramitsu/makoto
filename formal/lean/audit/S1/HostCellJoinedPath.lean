import HostCellRaceFinish

/-! The transition bound includes the handoff to the scheduler.
    An enabled successor is required until the indicated result. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

inductive Finishes {X : Type} (step : X → X → Prop) (result : X) : Nat → X → Prop where
  | done {n : Nat} (stop : ∀ y, ¬step result y) : Finishes step result n result
  | move {n : Nat} {x : X} (can : ∃ y, step x y)
      (all : ∀ y, step x y → Finishes step result n y) : Finishes step result (n+1) x

variable {X : Type} {step : X → X → Prop} {target x y : X} {n k : Nat}

theorem relax (h : Finishes step target k x) (extra : k ≤ n) :
    Finishes step target n x := by
  induction h generalizing n with
  | done stop => exact .done stop
  | move can _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .move can (fun _ move => ih _ move (by omega))

theorem shorten (h : Finishes step target n x) (go : step x y) :
    0 < n ∧ Finishes step target (n-1) y := by
  cases h with
  | done stop => exact (stop _ go).elim
  | move _ all => exact ⟨by omega,all y go⟩

inductive Path {X : Type} (step : X → X → Prop) (x : X) : Nat → X → Prop where
  | here : Path step x 0 x
  | more {n : Nat} {y z : X} (pre : Path step x n y) (go : step y z) : Path step x (n+1) z

theorem residual (h : Finishes step target n x) (run : Path step x k y) :
    k ≤ n ∧ Finishes step target (n-k) y := by
  induction run with
  | here => exact ⟨Nat.zero_le _,h⟩
  | more _ go ih =>
    have after := shorten ih.2 go
    exact ⟨by omega,by rw [← Nat.sub_sub]; exact after.2⟩

theorem prepend {z : X} (go : step x y) (h : Path step y k z) : Path step x (k+1) z := by
  induction h with
  | here => exact .more .here go
  | more _ last prev => exact .more prev last

theorem terminal (h : Finishes step target n x) :
    (∃ k, Path step x k target) ∧ ((∀ y, ¬ step x y) ↔ x = target) := by
  have run : ∃ k, Path step x k target ∧ ∀ y, ¬step target y := by
    induction h with
    | done stop => exact ⟨0,.here,stop⟩
    | move can _ ih =>
      obtain ⟨y,go⟩ := can
      obtain ⟨k,tail,stop⟩ := ih y go
      exact ⟨k+1,prepend go tail,stop⟩
  obtain ⟨k,path,stop⟩ := run
  refine ⟨⟨_,path⟩,?_,fun eq => eq.symm ▸ stop⟩
  intro no
  cases h with
  | done => rfl
  | move can => exact (no _ can.choose_spec).elim

#print axioms residual
#print axioms terminal

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
