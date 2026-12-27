import SharedHeapTable

/-! Binding a successful optional moves the slot. A SharedClone adds
    one reference to the same allocation without advancing either
    resource stream. Removing the last reference retires all owners. -/
namespace Makoto.S1.Raw.Full.SharedHeap
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {s : State} {i j dst : Nat} {aliases : List Nat} {c : Cell}
    {rs : List Entry} {e : Entry}

def expose (s : State) (src dst : Nat) : Option State := do
  guard (free s dst)
  let (.pending _ (some c),rs) ← pick src s.cells | none
  return {s with cells := .active dst [] c :: rs}

def alias (oracle : Heap.Oracle) (s : State) (src dst : Nat) : Option State := do
  guard (free s dst)
  let (.active i js c,rs) ← pick src s.cells | none
  let some (.cloned _,k) := Heap.run oracle s.data.next (.sharedClone c.value) | none
  return ⟨{s.data with next := k},.active dst (i::js) c::rs⟩

theorem exposed (valid : Good s) (source : pick i s.cells = some (.pending i (some c),rs))
    (slot : free s dst = true) :
    let t := {s with cells := .active dst [] c :: rs}
    expose s i dst = some t ∧ Good t ∧ t.books.Perm s.books ∧
      (i::t.roots).Perm (dst::s.roots) := by
  obtain ⟨_,roots,ids⟩ := focus source
  obtain ⟨fresh,hole⟩ := vacant slot
  change (i::rs.flatMap Entry.roots).Perm s.roots at roots
  have paid := (ids.append_left s.data.store.inventory).append_right s.data.stock
  have order := (List.Perm.swap dst i (rs.flatMap Entry.roots)).trans (roots.cons dst)
  have distinct := order.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,valid.unique⟩)
  refine ⟨by simp [expose,slot,source,guard],⟨paid.nodup_iff.mpr valid.owners,
    (List.nodup_cons.mp distinct).2,?_⟩,paid,order⟩
  intro l hit
  rcases List.mem_cons.mp (show l ∈ dst :: rs.flatMap Entry.roots from hit) with rfl | rest
  · exact hole
  · exact valid.holes _ (roots.mem_iff.mp (List.mem_cons_of_mem i rest))

theorem cloned (valid : Good s) (source : pick i s.cells = some (.active j aliases c,rs))
    (slot : free s dst = true) (oracle : Heap.Oracle) :
    let t := {s with cells := .active dst (j::aliases) c::rs}
    alias oracle s i dst = some t ∧ Good t ∧ t.books.Perm s.books ∧
      t.roots.Perm (dst::s.roots) ∧ i ∈ j::aliases ∧ t.data = s.data := by
  obtain ⟨hit,roots,ids⟩ := focus source
  have paid := (ids.append_left s.data.store.inventory).append_right s.data.stock
  refine ⟨by simp [alias,source,slot,Heap.run,guard],
    valid.grow slot paid (roots.cons dst) (fun _ _ h => h),paid,roots.cons dst,hit,rfl⟩

def rest (i : Nat) : Entry → List Nat
  | .pending .. => []
  | .active j js _ => (j::js).erase i

def retire (s : State) (ids : List Nat) (rs : List Entry) : State :=
  ⟨{s.data with store := {s.data.store with retired := ids ++ s.data.store.retired}},rs⟩

def remove (s : State) (i : Nat) (e : Entry) (rs : List Entry) : State :=
  match e,rest i e with
  | .active _ _ c,j::js => {s with cells := .active j js c :: rs}
  | _,_ => retire s e.ids rs

def drop (s : State) (i : Nat) : Option State := do
  let (e,rs) ← pick i s.cells
  return remove s i e rs

private theorem erase (ok : pick i s.cells = some (e,rs)) :
    (i::(remove s i e rs).roots).Perm s.roots ∧
    (remove s i e rs).books.Perm s.books ∧
    (remove s i e rs).data.store.retired =
      (if (rest i e).isEmpty then e.ids else []) ++ s.data.store.retired := by
  obtain ⟨hit,roots,ids⟩ := focus ok
  have last : (retire s e.ids rs).books.Perm s.books := by
    rw [List.perm_iff_count]
    intro a
    have paid := ids.count_eq a
    simp only [State.books,retire,Store.inventory,Store.ids,List.flatMap_cons,List.count_append] at paid ⊢
    omega
  cases e with
  | pending k x =>
    simp only [Entry.roots,List.mem_singleton] at hit
    subst k
    exact ⟨roots,last,rfl⟩
  | active k ks x =>
    have order := ((List.perm_cons_erase (show i ∈ k::ks from hit)).append_right
      (rs.flatMap Entry.roots)).symm.trans roots
    change (i :: (rest i (.active k ks x) ++ rs.flatMap Entry.roots)).Perm s.roots at order
    cases h : rest i (.active k ks x) with
    | nil =>
      rw [h,List.nil_append] at order
      simp only [remove,h]
      exact ⟨order,last,rfl⟩
    | cons l ls =>
      rw [h] at order
      simp only [remove,h]
      exact ⟨order,(ids.append_left s.data.store.inventory).append_right s.data.stock,rfl⟩

theorem dropped (valid : Good s) (ok : pick i s.cells = some (e,rs)) :
    let t := remove s i e rs
    drop s i = some t ∧ Good t ∧ t.books.Perm s.books ∧ (i::t.roots).Perm s.roots ∧
    t.data.store.retired = (if (rest i e).isEmpty then e.ids else []) ++ s.data.store.retired ∧
    t.data.next = s.data.next ∧ t.data.stock = s.data.stock := by
  obtain ⟨roots,paid,history⟩ := erase ok
  have data : (remove s i e rs).data.store.locals = s.data.store.locals ∧
      (remove s i e rs).data.next = s.data.next ∧ (remove s i e rs).data.stock = s.data.stock := by
    unfold remove
    split <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨by simp [drop,ok],⟨paid.nodup_iff.mpr valid.owners,
    (List.nodup_cons.mp (roots.nodup_iff.mpr valid.unique)).2,?_⟩,paid,roots,history,data.2⟩
  intro j hit
  unfold Vacant
  rw [data.1]
  exact valid.holes j (roots.mem_iff.mp (List.mem_cons_of_mem i hit))

end Makoto.S1.Raw.Full.SharedHeap
