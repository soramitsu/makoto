import TaskRegistry
import EchoSharedTask

/-! Use the scheduler registry to prove preservation of the entire
    pool's rights, including rights held by unrelated suspended tasks.
    A live worker in a valid pool gives both cell lookup premises. -/
namespace Makoto.S1.SharedCells
open Tasks Tasks.Rights
set_option autoImplicit false

variable {V F : Type} {r after : Pool Bundle V} {q : Bundle}
  {i t tag root : Nat} {s : Spec Bundle V} {copies : List Handle}

theorem preserved [DecidableEq V] {machine : Tasks.Machine Bundle V F}
    (good : Good rights r) (valid : r.Valid s root)
    (live : r.tasks.read i = some (.live t q)) (allowed : copies ⊆ q.cells)
    (ran : Fire machine r i t (dispatch q copies tag) (.running after)) :
    Good rights after ∧ after.cells = r.cells ∧
    (after.tasks = r.tasks ∨
      (after.tasks.read i = some (.live t (resume q tag (some r.tasks.next))) ∧
        after.tasks.read r.tasks.next = some (.live tag {cells := copies}) ∧
        after.tasks.next = r.tasks.next + 1)) := by
  have ok := (transfer (tag := tag) machine).mpr allowed
  rcases (spawn machine r i t _).mp ran with no | yes
  · cases no
    refine ⟨good.resume live ok.1,rfl,.inl ?_⟩
    have unchanged : (r.resume i t q).tasks.read = r.tasks.read := by
      funext j
      by_cases same : j = i
      · subst j; simp [Pool.resume,Table.put,live]
      · simp [Pool.resume,Table.put,same]
    exact congrArg (fun f => Table.mk r.tasks.next f) unchanged
  · cases yes
    have fresh : ∀ j, ¬ rights q (.worker r.tasks.next j) := by
      intro j owns
      exact good.freshTask valid tag i _ ⟨t,q,live,owns⟩ rfl
    obtain ⟨new,separate⟩ := ok.2.2 r.tasks.next fresh
    have ne := Nat.ne_of_lt (valid.tasks.2 _ _ live).1.2
    refine ⟨good.spawn valid live ok.2.1 new separate,rfl,.inr ⟨?_,?_,rfl⟩⟩
    · simp [Pool.resume,Table.push,Table.put,ne]
    · simp [Pool.resume,Table.push,Table.put]

theorem located {h : Handle} (good : Good rights r) (valid : r.Valid s root)
    (live : r.tasks.read i = some (.live t q)) (mem : h ∈ q.cells) :
    0 < h.id ∧ h.id < r.cells.next ∧
      ∃ v, r.cells.read h.id = some ⟨h.kind,h.tag,v⟩ ∧ s.cell h.tag v := by
  obtain ⟨v,read⟩ := good.present i h.ticket ⟨t,q,live,.inl ⟨h,mem,rfl⟩⟩
  obtain ⟨⟨lo,hi⟩,ok⟩ := valid.cells.2 _ _ read
  exact ⟨lo,hi,v,read,ok⟩

#print axioms preserved
end Makoto.S1.SharedCells

namespace Makoto.S1.EchoShared
open Schema SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Tasks Tasks.Rights

theorem registered {r : Tasks.Pool Bundle EchoLock.V} {spec : Spec Bundle EchoLock.V}
    {i t root j k tag : Nat} (good : Good rights r) (valid : r.Valid spec root)
    (live : r.tasks.read i =
      some (.live t (bundle (worker (mutexHandle j) (counter k tag)) []))) :
    0 < j ∧ 0 < k ∧ j ≠ k ∧
      ∃ old count, r.cells.read j = some ⟨.mutex,2,old⟩ ∧ spec.cell 2 old ∧
        r.cells.read k = some ⟨.atomic,tag,count⟩ ∧ spec.cell tag count := by
  obtain ⟨m,_,old,left,ok⟩ := located (h := mutexHandle j) good valid live List.mem_cons_self
  obtain ⟨a,_,count,right,typed⟩ := located (h := counter k tag) good valid live
    (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨m,a,?_,old,count,left,ok,right,typed⟩
  intro eq
  subst k
  change r.cells.read j = some ⟨.mutex,2,old⟩ at left
  change r.cells.read j = some ⟨.atomic,tag,count⟩ at right
  rw [left] at right
  cases right

#print axioms registered
end Makoto.S1.EchoShared
