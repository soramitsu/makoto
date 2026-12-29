import HostWorkerCoopSurvey

/-! Every old schedule is checked through its final control point.
    If it is blocked before exit there must be a priced refusal here.
    The maximum charge itself occurs on an actual continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

theorem status (rows : Roster s.pool) (ok : survey p b d high m (n+1) s = some k)
    (le : k ≤ fee) :
    Reviewed p b d high m s fee ∧
      (Ready p b d m s ∨ ∃ j, j ≤ fee ∧ Trigger p b d high m s j) := by
  obtain ⟨here,later,left,pass,_,rfl⟩ := inspected ok
  refine ⟨scanned rows left (by omega),?_⟩
  by_cases pay : 0 < here
  · exact .inr ⟨here,by omega,triggered left pay⟩
  left
  constructor
  · intro i tag w live
    rcases scanned rows left (Nat.le_refl here) i tag w live with ready|⟨_,cost,_⟩
    · exact ready
    omega
  rcases pass with pos|done|more
  · contradiction
  · exact .inl done
  cases h : moves p b d m s with
  | nil => simp [h] at more
  | cons u rest =>
    have mem : u ∈ moves p b d m s := by simp [h]
    obtain ⟨choice,_,hit⟩ := List.mem_filterMap.mp mem
    exact .inr ⟨choice,u,hit⟩

theorem witness (origin : Origins p b m) (ok : survey p b d high m n s = some fee)
    (pay : 0 < fee) :
    ∃ plan t, play p b d m s plan = some t ∧ Trigger p b d high m t fee := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨here,later,left,_,right,rfl⟩ := inspected ok
    by_cases large : later ≤ here
    · rw [Nat.max_eq_left large]
      exact ⟨[],s,rfl,triggered left (by omega)⟩
    rcases (Refill.Automatic.bounded right).2 with zero|mem
    · omega
    obtain ⟨u,first,hit⟩ := List.mem_map.mp mem
    obtain ⟨choice,go,_⟩ := picked origin first
    obtain ⟨plan,v,run,problem⟩ := ih (s := u) (by rw [Nat.max_eq_right (by omega : here ≤ later)];exact hit)
    exact ⟨choice::plan,v,Option.bind_eq_some_iff.mpr ⟨u,go,run⟩,problem⟩

#print axioms status
#print axioms witness
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
