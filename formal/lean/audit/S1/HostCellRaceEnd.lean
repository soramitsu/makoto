import HostCellDecisionBytes

/-! A bound over actual scheduler steps, counting a terminal
    action. A running pool must have a successor and every successor
    must satisfy a strictly smaller bound. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

inductive Ends (m : Mutex.Machine) : Nat → State → Prop where
  | limit {n : Nat} : Ends m n (.fault .limit)
  | progress {n : Nat} {a : Table} (live : ∃ y, Tasks.Step m (.running a) y)
      (all : ∀ y, Tasks.Step m (.running a) y → Ends m n y) : Ends m (n+1) (.running a)

variable {m : Mutex.Machine} {n k : Nat} {x y : State} {path : Nat → State} {ids : Nat → Nat}

theorem shorter (h : Ends m n x) (move : Tasks.Step m x y) :
    0 < n ∧ Ends m (n-1) y := by
  cases h with
  | limit => cases move
  | progress _ all => exact ⟨by omega,all y move⟩

theorem completes (h : Ends m n x) :
    Tasks.Reachable m x (.fault .limit) ∧ (Stopped m x → x = .fault .limit) := by
  induction h with
  | limit => exact ⟨.refl,fun _ => rfl⟩
  | progress live _ ih =>
    obtain ⟨y,step⟩ := live
    refine ⟨?_,fun no => False.elim (no _ step)⟩
    have out := (ih y step).1
    have append : ∀ {r s t : State}, Tasks.Reachable m r s → Tasks.Reachable m s t →
        Tasks.Reachable m r t := by
      intro r s t before after
      induction after with
      | refl => exact before
      | step _ move prev => exact .step prev move
    exact append (.step .refl step) out

theorem remaining (h : Ends m n x) (path : Tasks.Reachable m x y) :
    ∃ k, k ≤ n ∧ Ends m k y := by
  induction path with
  | refl => exact ⟨n,Nat.le_refl _,h⟩
  | step _ step ih =>
    obtain ⟨k,le,old⟩ := ih
    exact ⟨k-1,by omega,(shorter old step).2⟩

theorem bounded (h : Ends m n (path 0)) (run : Decision.Run m path ids k) :
    k ≤ n ∧ Ends m (n-k) (path k) := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,h⟩
  | succ k ih =>
    have prior := ih (fun i lt => run i (by omega))
    have last := shorter prior.2 (run k (by omega)).move
    exact ⟨by omega,by rw [← Nat.sub_sub]; exact last.2⟩

def Settles (m : Mutex.Machine) (n : Nat) (a : Table) :=
  (∀ (path : Nat → State) ids k, path 0 = .running a → Decision.Run m path ids k → k ≤ n) ∧
  ∀ y, Tasks.Reachable m (.running a) y →
    Tasks.Reachable m y (.fault .limit) ∧ (Stopped m y ↔ y = .fault .limit)

theorem settles {a : Table} (h : Ends m n (.running a)) : Settles m n a := by
  constructor
  · intro path ids k start run
    exact (bounded (start.symm ▸ h) run).1
  · intro y reached
    obtain ⟨_,_,endAt⟩ := remaining h reached
    refine ⟨(completes endAt).1,(completes endAt).2,?_⟩
    rintro rfl _ step
    cases step

#print axioms bounded
#print axioms settles

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
