import NestedLoanTypes

/-! End-to-end write-back for the mixed adapter. The optional destination
is installed after restoration. It cannot interfere with any successful
loan read because the destination slot had to be empty. -/
namespace Makoto.S1.Loans.Nested

variable {base s t entry out : Frame} {l : Loan} {ls : List Loan}
  {p : Mixed.Plan} {v : Value} {ps : List Proj} {path : Path} {n : Nat}

private theorem index_insert {m i : Nat} (empty : s n = none) (idx : index s m = some i) :
    index (setSlot s n (some v)) m = some i := by
  have ne : m ≠ n := by
    intro eq
    simp [index,eq,empty] at idx
  simpa [index,setSlot,ne] using idx

theorem Linked.insert (empty : s n = none) (h : Linked s ps path) :
    Linked (setSlot s n (some v)) ps path := by
  induction h with
  | here => exact .here
  | field _ ih => exact .field ih
  | index slot _ ih => exact .index (index_insert empty slot) ih
  | range lo hi => exact .range (index_insert empty lo) (index_insert empty hi)

theorem read_insert {x : Value} (form : Supported l.place.path) (empty : s n = none)
    (seen : read s l = some x) : read (setSlot s n (some v)) l = some x := by
  obtain ⟨q,y,⟨link,r,src,atRoot⟩,live,shown⟩ := focus_of_read form seen
  have ne : l.place.root ≠ n := by intro eq; rw [eq,empty] at src; contradiction
  have next : Focus (setSlot s n (some v)) l q y :=
    ⟨link.insert empty,r,(slot_frame _ _ ne).trans src,atRoot⟩
  exact next.replay live shown

theorem Replies.returned (h : Replies p.loans entry out) : Mixed.returned p out = true := by
  apply List.all_eq_true.mpr
  intro a mem
  cases ex : a.exclusive with
  | false => simp
  | true =>
    obtain ⟨_,_,_,posted,live,_⟩ := (h a mem).2 ex
    simp [readSlot,guard,posted,live]

theorem Input.result (h : Input entry out s l) : ∃ x, expected entry out l = some x := by
  unfold expected
  split
  · rename_i ex
    obtain ⟨_,_,_,posted,_⟩ := h.reply ex
    exact ⟨_,posted⟩
  · obtain ⟨_,_,src⟩ := h.read
    exact ⟨_,src⟩

/-- Covers the complete result frame, including shared loan readbacks,
by-value moves, protected slots and every dynamic address outside the
write footprint. -/
structure Completed (p : Mixed.Plan) (s base entry out : Frame) (v : Value) (t : Frame) : Prop where
  actions : Walk out base p.loans t
  orders : ∀ gs, p.loans.Perm gs → Mixed.finish {p with loans := gs} base out v =
    some (Mixed.result p t v)
  reads : ∀ l ∈ p.loans, read (Mixed.result p t v) l = expected entry out l
  outside : ∀ a : Dynamic.Address, p.dst ≠ some a.root → p.moved a.root = false →
    a.free base p.loans → a.get (Mixed.result p t v) = a.get s
  moves : ∀ i, p.moved i = true → p.dst ≠ some i → Mixed.result p t v i = none

theorem finish (init : Mixed.prepare s p = some (base,entry))
    (answers : Replies p.loans entry out) (v : Value) :
    ∃ t, Completed p s base entry out v t := by
  obtain ⟨check,_,seed,snap⟩ := Mixed.prepared init
  have ready := pending snap answers
  obtain ⟨t,path,back,_,orders⟩ := restore_any snap answers
  have allOrders (gs) (order : p.loans.Perm gs) :
      Mixed.finish {p with loans := gs} base out v = some (Mixed.result p t v) := by
    have live : Mixed.returned {p with loans := gs} out = true :=
      Replies.returned (entry := entry) (fun l h => answers l (order.mem_iff.mpr h))
    rw [Mixed.finish,live]
    simp [guard,orders gs order,Mixed.result]
  have completed : Mixed.finish p base out v = some (Mixed.result p t v) :=
    allOrders _ (.refl _)
  refine ⟨t,path,allOrders,?_,fun _ dst kept off => Mixed.finish_frame init completed dst kept off,?_⟩
  · intro a mem
    have restored := back a mem
    cases dst : p.dst with
    | none => simpa [Mixed.result,dst] using restored
    | some i =>
      have vacant : s i = none := (Mixed.checked_destination check i).resolve_left
        (fun no => no dst)
      have saved : base i = none := by simp [Mixed.consumed init i,vacant]
      have locked : protectedSlot p.loans i := by
        intro g hg _ eq
        obtain ⟨_,seen,_⟩ := (ready.valid g hg).read
        obtain ⟨_,_,focus,_⟩ := focus_of_read (answers g hg).1 seen
        obtain ⟨_,src,_⟩ := focus.source
        rw [← eq,saved] at src
        contradiction
      have empty := (restore_frame path.restores locked).trans saved
      obtain ⟨x,expectedEq⟩ := (ready.valid a mem).result
      simp only [Mixed.result,dst,expectedEq]
      exact read_insert (answers a mem).1 empty (restored.trans expectedEq)
  · intro i moved dst
    have saved : base i = none := by simp [Mixed.consumed init i,moved]
    have untouched : protectedSlot p.loans i :=
      fun l h _ => (Mixed.move_loan check moved l h).1
    have empty := (restore_frame path.restores untouched).trans saved
    cases target : p.dst with
    | none => simpa [Mixed.result,target] using empty
    | some k =>
      have ne : i ≠ k := by intro eq; exact dst (eq.symm ▸ target)
      simpa [Mixed.result,target,setSlot,ne] using empty

theorem routine {code : Regions.Core.Routine}
    (started : code.prepare s = some (base,entry))
    (returned : Regions.Core.run code.plan.id code.helper entry = some out)
    (answers : Replies code.plan.loans entry out) :
    ∃ t, (∀ l ∈ code.plan.loans, read t l = expected entry out l) ∧
      ∀ gs, code.plan.loans.Perm gs → code.resume s gs = some t := by
  obtain ⟨_,_,prepared⟩ := Option.bind_eq_some_iff.mp started
  obtain ⟨t,h⟩ := finish prepared answers .unit
  refine ⟨_,h.reads,fun gs order => ?_⟩
  simp [Regions.Core.Routine.resume,Regions.Core.Routine.invoke,started,returned]
  exact h.orders gs order

end Makoto.S1.Loans.Nested
