import HostHeapExportLabels

/-! Each source call spends exactly one draw. A denial records the
    same empty option as the intrinsic and immediately retires the
    moved payload. A grant also consumes the next fresh name. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {args : List Full.Value} {base d i j : Nat} {r : Inventory} {s : State}

theorem allocatedAt (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Aligned p f a o args base r s) (stock : 0 < s.data.stock.length)
    (linked : linkedOp p a i .SharedTryNew = true)
    (live : j ∈ r.unused) (apart : d ∉ r.unused) (fresh : d ∉ r.openCells.map Pending.dst)
    (typed : typedAt f d (.Option (.Shared a.ty)) = true) :
    ∃ t, effect p f a o s (make d i j) = some t ∧ Aligned p f a o args base (create r d i j) t ∧
      s.data.store.retired <:+ t.data.store.retired ∧
      s.data.stock.length ≤ t.data.stock.length+1 := by
  obtain ⟨id,ids,supply⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
  obtain ⟨x,t,arg,fit,alive,read,paid,rest⟩ := inv.left.move h good live
  have opened : SharedHeap.free s d = true := by
    have hole := (inv.left.slots d (atLocal typed).1).trans (if_neg apart)
    simp [SharedHeap.free,State.roots,inv.matched.roots,hole,fresh,Full.empty,Value.kind,Value.children]
  have far : away s d (.Move j) = true := by
    have diff : j ≠ d := fun eq => apart (eq ▸ live)
    have absent : j ∉ s.roots := by
      intro member
      have hole := inv.good.holes j member
      have lt := inv.left.active j live
      have inside : j < f.locals.length := Nat.lt_of_lt_of_le (good.count ▸ lt) h.length
      have current := (inv.left.slots j inside).trans ((if_pos live).trans arg)
      cases Option.some.inj (current.symm.trans hole)
      contradiction
    simp [away,Calls.moved,diff,absent]
  obtain ⟨ran,safe,_,_,time⟩ := allocated inv.good opened far read supply o
  let next := if o s.data.next then drawn s d x t id ids else denied s d x t
  have act : effect p f a o s (make d i j) = some next := by
    simp only [effect,make,linked,h.alloc,typed,Bool.and_true,read,fit,guard,
      ite_true,Option.bind_eq_bind,Option.bind_some]
    exact ran
  have answer : Heap.run o (base+r.draws) (.sharedTryNew x) =
      some (.allocated (if o (base+r.draws) then some x else none),base+r.draws+1) := by
    rw [Heap.run]
  have receipt := SharedHeap.contract (op := .sharedTryNew x) linked trivial answer
  have issued (c : Option Cell)
      (same : c.map (·.value) = (if o (base+r.draws) then some x else none)) :
      Issued p a o args base ⟨d,j,i,r.draws⟩ c := by
    refine ⟨x,arg,fit,alive,same,?_⟩
    rw [same]
    exact ⟨answer,receipt⟩
  refine ⟨next,act,⟨safe,?_,?_,time.trans (by simp [create,inv.next,Nat.add_assoc])⟩,?_,?_⟩
  · unfold next
    split <;> exact rest
  · unfold next
    split
    · rename_i yes
      exact ⟨rfl,issued (some ⟨id,x⟩) (by rw [← inv.next,if_pos yes];rfl),inv.matched⟩
    · rename_i no
      exact ⟨rfl,issued none (by rw [← inv.next,if_neg no];rfl),inv.matched⟩
  · unfold next
    split
    · change _ <:+ t.retired
      rw [paid]
      exact List.suffix_refl _
    change _ <:+ x.owners ++ t.retired
    rw [paid]
    exact List.suffix_append _ _
  · unfold next
    split <;> simp [drawn,denied,supply]

#print axioms allocatedAt
end Makoto.S1.HostReserve.Shared.Export
