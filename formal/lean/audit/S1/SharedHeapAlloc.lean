import SharedHeapTable
import DataCallConserve

/-! The existing operand machine moves the payload out. The existing
    heap oracle alone chooses the answer. In either case all payload
    owners are accounted for, including owners nested inside the value. -/
namespace Makoto.S1.Raw.Full.SharedHeap
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

def drawn (s : State) (dst : Nat) (x : Full.Value) (t : Store)
    (id : Nat) (rest : List Nat) : State :=
  ⟨⟨t,s.data.next+1,rest⟩,.pending dst (some ⟨id,x⟩)::s.cells⟩

def denied (s : State) (dst : Nat) (x : Full.Value) (t : Store) : State :=
  ⟨⟨{t with retired := x.owners ++ t.retired},s.data.next+1,s.data.stock⟩,
    .pending dst none::s.cells⟩

def away (s : State) (dst : Nat) (o : Schema.Operand) :=
  (Calls.moved o).all fun i => !(dst :: s.roots).contains i

def allocate (oracle : Heap.Oracle) (s : State) (dst : Nat) (o : Schema.Operand) :
    Option State := do
  guard (free s dst && away s dst o)
  let (x,t) ← readOperand s.data.store o
  match Heap.run oracle s.data.next (.sharedTryNew x),s.data.stock with
  | some (.allocated (some y),_),id::rest => return drawn s dst y t id rest
  | some (.allocated none,_),_ => return denied s dst x t
  | _,_ => none

variable {s u : State} {dst id : Nat} {o : Schema.Operand} {x : Full.Value}
  {t : Store} {rest : List Nat} {oracle : Heap.Oracle}

private theorem holds (left : away s dst o = true)
    (read : readOperand s.data.store o = some (x,t)) :
    ∀ j ∈ dst :: s.roots, Vacant s.data.store j → Vacant t j := by
  intro j hit hole
  have other : j ∉ Calls.moved o := by
    intro taken
    have no := List.all_eq_true.mp left j taken
    simp [hit] at no
  unfold Vacant
  rw [(Calls.operandSame other read).2]
  exact hole

/-- Successful allocation consumes the next available identity exactly
    once. Refusal retires the moved payload, including nested owners. -/
theorem allocated (valid : Good s) (slot : free s dst = true)
    (left : away s dst o = true) (read : readOperand s.data.store o = some (x,t))
    (stock : s.data.stock = id :: rest) (oracle : Heap.Oracle) :
    let r := if oracle s.data.next then drawn s dst x t id rest else denied s dst x t
    allocate oracle s dst o = some r ∧ Good r ∧ r.books.Perm s.books ∧
    r.roots = dst::s.roots ∧ r.data.next = s.data.next+1 := by
  cases choice : oracle s.data.next
  · have paid : (denied s dst x t).books.Perm s.books := by
      rw [List.perm_iff_count]
      intro a
      have count := (operandCount a read).1
      simp only [State.books,denied,Store.inventory,Store.ids,List.flatMap_cons,Entry.ids,
        List.nil_append,List.count_append] at count ⊢
      omega
    refine ⟨?_,valid.grow slot paid (.refl _) (holds (t := t) left read),paid,rfl,rfl⟩
    simp [allocate,slot,left,read,Heap.run,choice,guard]
  · have paid : (drawn s dst x t id rest).books.Perm s.books := by
      rw [List.perm_iff_count]
      intro a
      have count := (operandCount a read).1
      simp only [State.books,drawn,stock,List.flatMap_cons,Entry.ids,Cell.ids,
        List.count_append,List.count_cons]
      omega
    refine ⟨?_,valid.grow slot paid (.refl _) (holds (t := t) left read),paid,rfl,rfl⟩
    simp [allocate,slot,left,read,Heap.run,choice,stock,guard]

theorem refusal (slot : free s dst = true) (left : away s dst o = true)
    (read : readOperand s.data.store o = some (x,t)) (no : oracle s.data.next = false) :
    allocate oracle s dst o = some (denied s dst x t) := by
  simp [allocate,slot,left,read,Heap.run,no,guard]

theorem short (emptyStock : s.data.stock = []) (yes : oracle s.data.next = true) :
    allocate oracle s dst o = none := by
  simp [allocate,emptyStock,Heap.run,yes]

end Makoto.S1.Raw.Full.SharedHeap
