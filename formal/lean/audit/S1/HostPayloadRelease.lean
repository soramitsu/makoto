import HostPayloadDelta

/-! A release by a task cannot retire the allocation while another
    handle to it remains in a published cell. Count each occurrence,
    including repetitions in one payload or one result. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s t : State}
    {a b : Tasks.Pool Q V} {i j tag root : Nat}
    {q : Q} {m : Tasks.Machine Q V F} {spec : Tasks.Spec Q V}


variable {read : Tasks.Cell V → List Nat} {id : Nat} {h : Books V}
    {src slot : Nat} {xs : List Nat} {c : Cell} {rs : List Entry}

theorem inCell (idx : j < h.next) (hit : id ∈ held read (h.read j)) :
    0 < count read h id := by
  have more := replace (read := read) idx none id
  rw [show held read none = [] from rfl,List.count_nil] at more
  have pos := List.count_pos_iff.mpr hit
  omega

theorem inTask (idx : i < a.tasks.next) (hit : id ∈ view.ids (a.tasks.read i)) :
    0 < view.count a.tasks id := by
  have more := put view idx none id
  rw [show view.ids none = [] from rfl,List.count_nil] at more
  have pos := List.count_pos_iff.mpr hit
  omega

theorem retiredLast (ok : Holds view read s a)
    (found : pick src s.cells = some (.active slot xs c,rs)) (ran : drop s src = some t) :
    t.data.store.retired = (if total view read a c.id = 1 then c.ids else []) ++
      s.data.store.retired := by
  obtain ⟨_,op,_,_,paid⟩ := releaseBalance ok.good found
  rw [ran] at op
  cases op
  rw [← ok.counts]
  exact paid

theorem retained (ok : Holds view read s a)
    (found : pick src s.cells = some (.active slot xs c,rs)) (ran : drop s src = some t)
    (job : i < a.tasks.next) (owns : c.id ∈ view.ids (a.tasks.read i))
    (idx : j < a.cells.next) (also : c.id ∈ held read (a.cells.read j)) :
    t.data.store.retired = s.data.store.retired := by
  have x := inCell idx also
  have y := inTask (a := a) job owns
  have many : total view read a c.id ≠ 1 := by unfold total; omega
  rw [retiredLast ok found ran, if_neg many,List.nil_append]

#print axioms inCell
#print axioms inTask
#print axioms retiredLast
#print axioms retained
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload
