import TaskRights
import Heap

/-! A task may retain shared references to mutex and atomic cells but
    cannot consume those cells. Worker rights remain exclusive. The
    handle bundle is the projection used for this transfer proof. -/
namespace Makoto.S1.SharedCells
open Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Handle where
  id : CellId
  kind : Tasks.Kind
  tag : Tag

structure Bundle where
  cells : List Handle
  workers : List (TaskId × Tag) := []

def Handle.ticket (h : Handle) : Ticket := .cell h.id h.kind h.tag false

def rights (q : Bundle) (t : Ticket) : Prop :=
  (∃ h ∈ q.cells, t = h.ticket) ∨ ∃ w ∈ q.workers, t = .worker w.1 w.2

def resume (q : Bundle) (tag : Tag) : Option TaskId → Bundle
  | none => q
  | some j => {q with workers := (j,tag)::q.workers}

def dispatch {V F : Type} (q : Bundle) (copies : List Handle) (tag : Tag) :
    Action Bundle V F :=
  .spawn tag {cells := copies} (resume q tag)

variable {V F : Type} {q : Bundle} {copies : List Handle} {x : Ticket}
  {tag : Tag} {h : Handle} {m : Tasks.Machine Bundle V F}

theorem borrowed (ok : rights q (.cell h.id h.kind h.tag false)) :
    h ∈ q.cells := by
  rcases ok with ⟨a,mem,eq⟩ | ⟨_,_,eq⟩
  · cases h; cases a; cases eq; exact mem
  · contradiction

theorem noDestruction {j : CellId} {kind : Tasks.Kind} {t : Tag} :
    ¬ rights q (.cell j kind t true) := by
  rintro (⟨a,_,eq⟩ | ⟨_,_,eq⟩) <;> cases eq

theorem sharing (q : Bundle) (copies : List Handle) :
    Apart rights q {cells := copies} := by
  intro x y parent child eq
  rcases child with ⟨b,_,rfl⟩ | ⟨_,bad,_⟩
  · rcases parent with ⟨a,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ⟨Bool.false_ne_true,Bool.false_ne_true⟩
    · contradiction
  · contradiction

theorem transfer [DecidableEq V] (m : Tasks.Machine Bundle V F) :
    Transfer rights m q (dispatch q copies tag) ↔ copies ⊆ q.cells := by
  constructor
  · intro ok a mem
    exact borrowed (ok.2.1 a.ticket (.inl ⟨a,mem,rfl⟩))
  · intro allowed
    refine ⟨fun _ x => x,?_,fun j _ => ⟨?_,sharing _ _⟩⟩
    · rintro t (⟨a,mem,rfl⟩ | ⟨_,bad,_⟩)
      · exact .inl ⟨a,allowed mem,rfl⟩
      · contradiction
    · rintro t (⟨a,mem,rfl⟩ | ⟨w,mem,rfl⟩)
      · exact .inl (.inl ⟨a,mem,rfl⟩)
      · rcases List.mem_cons.mp mem with rfl | old
        · exact .inr rfl
        · exact .inl (.inr ⟨w,old,rfl⟩)

theorem childHasNoWorker (copies : List Handle) (j : TaskId) (t : Tag) :
    ¬ rights {cells := copies} (.worker j t) := by
  rintro (⟨h,_,eq⟩ | ⟨_,bad,_⟩)
  · contradiction
  · contradiction

theorem spawn [DecidableEq V] (m : Tasks.Machine Bundle V F)
    (r : Pool Bundle V) (i t : Nat) (out : Tasks.State Bundle V F) :
    Fire m r i t (dispatch q copies tag) out ↔
      out = .running (r.resume i t q) ∨
      out = .running {r with tasks :=
        (r.resume i t (resume q tag (some r.tasks.next))).tasks.push (.live tag {cells := copies})} := by
  constructor
  · intro step
    cases step
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact .spawnNo
    · exact .spawnYes

def give (o : Heap.Oracle) (n : Nat) (h : Handle) : Option Handle :=
  if o n then some h else none

theorem allocation (o : Heap.Oracle) (n : Nat) (h : Handle) :
    Heap.run o n (.sharedTryNew h) = some (.allocated (give o n h),n+1) ∧
    Heap.Post (.sharedTryNew h) (.allocated (give o n h)) ∧
    (give o n h = none ↔ o n = false) := by
  refine ⟨rfl,?_,?_⟩
  · refine ⟨trivial,?_⟩
    change ∃ x, Heap.Reply.allocated (give o n h) = .allocated x ∧ ∀ y, x = some y → y = h
    exact ⟨_,rfl,by cases g : o n <;> simp [give,g]⟩
  · cases g : o n <;> simp [give,g]

theorem clone (o : Heap.Oracle) (n : Nat) (h : Handle) :
    Heap.run o n (.sharedClone h) = some (.cloned h,n) ∧
    Heap.Post (.sharedClone h) (.cloned h) ∧
    Keep rights q {q with cells := h::q.cells} ↔ h ∈ q.cells := by
  constructor
  · intro ok
    exact borrowed (ok.2.2 h.ticket (.inl ⟨h,List.mem_cons_self,rfl⟩))
  · intro mem
    refine ⟨rfl,⟨trivial,rfl⟩,?_⟩
    rintro t (⟨a,first,rfl⟩ | ⟨w,old,rfl⟩)
    · rcases List.mem_cons.mp first with rfl | old
      · exact .inl ⟨_,mem,rfl⟩
      · exact .inl ⟨a,old,rfl⟩
    · exact .inr ⟨w,old,rfl⟩

#print axioms transfer
#print axioms spawn
#print axioms allocation
#print axioms clone
end Makoto.S1.SharedCells
