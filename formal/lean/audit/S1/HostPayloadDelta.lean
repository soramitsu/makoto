import HostPayloadCounts

/-! The local change is the exact difference of the combined
    scheduler and payload counts. Unchanged slots on either side
    never enter the balance premise. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s t : State}
    {a b : Tasks.Pool Q V} {i j tag root : Nat}
    {q : Q} {m : Tasks.Machine Q V F} {spec : Tasks.Spec Q V}

variable {read : Tasks.Cell V → List Nat} {old new : List Nat}

def Delta (v : View Q V) (read : Tasks.Cell V → List Nat) (a b : Tasks.Pool Q V)
    (old new : List Nat) :=
  ∀ id, total v read b id + old.count id = total v read a id + new.count id

theorem Delta.keep (diff : Delta view read a b old new) (ok : Holds view read s a)
    (pay : Balance s t old new) : Holds view read t b ∧ t.books.Perm s.books := by
  refine ⟨⟨pay.kept.1,fun id => ?_⟩,pay.kept.2⟩
  have h := pay.counts id
  rw [ok.counts] at h
  exact Nat.add_right_cancel (h.trans (diff id).symm)

variable {y : Tasks.Thread Q V} {v : V} {c : Tasks.Cell V}

theorem change (hit : a.tasks.read i = some (.live tag q)) (idx : i < a.tasks.next)
    (y : Tasks.Thread Q V) :
    Delta view read a {a with tasks := a.tasks.put i (some y)}
      (view.stack q) (view.ids (some y)) := by
  intro id
  have eq := put view idx (some y) id
  rw [hit] at eq
  rw [show view.ids (some (.live tag q)) = view.stack q from rfl] at eq
  simp only [total]
  omega

theorem fork (hit : a.tasks.read i = some (.live tag q)) (idx : i < a.tasks.next)
    (y z : Tasks.Thread Q V) :
    Delta view read a {a with tasks := (a.tasks.put i (some y)).push z}
      (view.stack q) (view.ids (some y) ++ view.ids (some z)) := by
  intro id
  have before := change (read := read) (view := view) hit idx y id
  simp only [total] at before
  simp only [total,push,List.count_append]
  omega

theorem reap {worker : Nat} (hit : a.tasks.read i = some (.live tag q))
    (idx : i < a.tasks.next) (done : a.tasks.read j = some (.done worker v))
    (bound : j < a.tasks.next) (y : Tasks.Thread Q V) :
    Delta view read a {a with tasks := (a.tasks.put i (some y)).put j none}
      (view.stack q ++ view.result v) (view.ids (some y)) := by
  have other : j ≠ i := by rintro rfl; cases hit.symm.trans done
  intro id
  have before := change (read := read) (view := view) hit idx y id
  have rest := put view (a := a.tasks.put i (some y)) bound none id
  rw [show (a.tasks.put i (some y)).read j = a.tasks.read j from if_neg other,done] at rest
  simp only [View.ids,List.count_nil] at rest
  simp only [total] at before
  simp only [total,List.count_append]
  omega

theorem deposit (hit : a.tasks.read i = some (.live tag q)) (idx : i < a.tasks.next)
    (y : Tasks.Thread Q V) (c : Tasks.Cell V) :
    Delta view read a ⟨a.tasks.put i (some y),a.cells.push c⟩
      (view.stack q) (view.ids (some y) ++ read c) := by
  intro id
  have before := change (read := read) (view := view) hit idx y id
  simp only [total] at before
  simp only [total,create,List.count_append]
  omega

theorem exchange (hit : a.tasks.read i = some (.live tag q)) (idx : i < a.tasks.next)
    (found : a.cells.read j = some c) (bound : j < a.cells.next)
    (y : Tasks.Thread Q V) (v : Option (Tasks.Cell V)) :
    Delta view read a ⟨a.tasks.put i (some y),a.cells.put j v⟩
      (view.stack q ++ read c) (view.ids (some y) ++ held read v) := by
  intro id
  have before := change (read := read) (view := view) hit idx y id
  have paid := replace (read := read) bound v id
  rw [found,held] at paid
  simp only [total] at before
  simp only [total,List.count_append]
  omega

#print axioms Delta.keep
#print axioms change
#print axioms fork
#print axioms reap
#print axioms deposit
#print axioms exchange
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
