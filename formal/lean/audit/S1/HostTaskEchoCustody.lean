import HostTaskEchoFiring

/-! Check the exact auxiliary slots at the spent caller and the
    next copy. The finite check relies on separation for indices
    beyond the checked local layout. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

namespace Again
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}


theorem roots (ok : sharedFrame q = true) :
    q.aux 12 = some (.shared (.mutex 1)) ∧ q.aux 17 = some (.shared (.atomic 2)) ∧
    ∃ x, Relay.Entry.Socket.descriptor q = some x ∧ 0 < x ∧ Raw.Data.inRange .I64 x = true ∧
      (store q).locals[26]? = some (number x .I64) := by
  simp only [sharedFrame,Bool.and_eq_true] at ok
  obtain ⟨_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨by assumption,by assumption,_,by assumption,ok.1.1,ok.1.2,ok.2⟩

theorem cleared (ok : sharedFrame q = true) (free : Separate q) :
    ∀ i, i ≠ 12 → i ≠ 17 → i ≠ 37 → i ≠ 38 → q.aux i = none := by
  intro i a b c d
  have test := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  by_cases h : i < (store q).locals.length
  · have clear := List.all_eq_true.mp test i (List.mem_range.mpr h)
    simpa [a,b,c,d] using clear
  cases e : q.aux i with
  | none => rfl
  | some v =>
    have atI := free i (by simp [e])
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at atI
    contradiction

theorem exactSlots (ok : sharedFrame q = true) (free : Separate q)
    (left : q.aux 37 = (Post.atLimit j).slots 37)
    (right : q.aux 38 = (Post.atLimit j).slots 38) :
    q.aux = (Post.atLimit j).slots := by
  obtain ⟨mutex,atom,_⟩ := roots ok
  funext i
  by_cases a : i = 12
  · subst i; rw [mutex]; cases j <;> rfl
  by_cases b : i = 17
  · subst i; rw [atom]; cases j <;> rfl
  by_cases c : i = 37
  · subst i; exact left
  by_cases d : i = 38
  · subst i; exact right
  rw [cleared ok free _ a b c d]
  cases j <;> simp [Post.atLimit,Post.source,EchoDetach.failure,setSlot,
    Mutex.Accept.fixed,EchoShared.install,Mutex.prior,a,b,c,d]

theorem limitSlots (ok : handles q = true) (free : Separate q) :
    ∃ yes, selection q = some (Post.selected yes) ∧
      q.aux = (Post.atLimit (Post.selected yes)).slots := by
  obtain ⟨⟨shared,_⟩,ok⟩ := show
      ((sharedFrame q = true ∧ poll q 1 = true) ∧ _) from by
    simpa only [handles,Bool.and_eq_true] using ok
  split at ok <;> try contradiction
  rename_i j selected
  unfold selection at selected
  split at selected <;> try contradiction
  · cases selected
    exact ⟨true,by unfold selection; simp_all [Post.selected],exactSlots shared free
      (by assumption) (by assumption)⟩
  · cases selected
    exact ⟨false,by unfold selection; simp_all [Post.selected],exactSlots shared free
      (by assumption) (by assumption)⟩

#print axioms roots
#print axioms cleared
#print axioms exactSlots
#print axioms limitSlots
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
