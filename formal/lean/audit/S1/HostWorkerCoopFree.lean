import HostWorkerCoopAudit

/-! A tree that asks for no additional time is precisely an
    already closed tree. No trial or second traversal is required. -/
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

theorem freeList {α : Type} (xs : List α) (f : α → Option Nat) :
    largest (xs.map f) = some 0 ↔ ∀ x ∈ xs, f x = some 0 := by
  induction xs with
  | nil => simp [Refill.Automatic.largest]
  | cons x xs ih =>
    rw [List.map_cons,Refill.Automatic.largest,List.forall_mem_cons,← ih]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨i,one,j,more,zero⟩
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      exact ⟨hi ▸ one,hj ▸ more⟩
    rintro ⟨one,more⟩
    exact ⟨0,one,0,more,rfl⟩

theorem freeSlot : price p b d high m s i = some 0 ↔
    (match s.pool.tasks.read i with
     | some (.live _ w) => answered p b d m s i w
     | _ => true) = true := by
  unfold price
  split
  · split
    · simp [*]
    split
    · split <;> simp [*]
    simp [*]
  simp

theorem free : survey p b d high m n s = some 0 ↔ Tree.finish p b d m n s = true := by
  induction n generalizing s with
  | zero => simp [survey,Tree.finish]
  | succ n ih =>
    simp only [survey,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq,Tree.finish,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_true_eq,allLive,List.all_eq_true]
    constructor
    · rintro ⟨x,here,_,pass,y,later,zero⟩
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst x y
      exact ⟨⟨fun _ mem => freeSlot.mp ((freeList _ _).mp here _ mem),
        or_assoc.mp pass |>.resolve_left (by omega)⟩,
        fun _ mem => ih.mp ((freeList _ _).mp later _ mem)⟩
    rintro ⟨⟨here,pass⟩,later⟩
    exact ⟨0,(freeList _ _).mpr fun i mem => freeSlot.mpr (here i mem),
      (),or_assoc.mpr (.inr pass),0,(freeList _ _).mpr fun v mem => ih.mpr (later v mem),rfl⟩

#print axioms freeList
#print axioms freeSlot
#print axioms free
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
