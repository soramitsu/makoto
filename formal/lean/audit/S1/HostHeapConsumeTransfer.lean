import HostHeapConsumeSwitch

/-! Returning from the producer moves the result owners to precisely
    one pending root in the suspended caller. Unissued names and all
    earlier retirements travel with the heap. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {a : Interface} {f : Func} {j : Job} {o : Heap.Oracle}
    {s : State} {c : Option Cell} {args : List Full.Value} {base : Nat}

theorem transfer (sel : Checked p a f j) (gone : s.data.store.ids = [])
    (final : Full.final (Export.engine a o) p j.fn s (Export.released s) c) :
    let t := installed f j.caller.dst s c
    Full.valid (engine a o) p f (inner j s) (home t) ∧ Good t := by
  let t := installed f j.caller.dst s c
  have perm := final.2.2.1
  have apart := final.2.2.2.1
  rw [Export.books,Export.books] at perm
  rw [Export.books] at apart
  have booksEq : t.books.Perm (Export.owners c ++ (Export.released s).books) := by
    rw [List.perm_iff_count]
    intro id
    cases c <;>
      simp [t,State.books,installed,Export.owners,Entry.ids,Store.inventory,gone,
        Export.released,show ∀ xs, (blank f xs).ids = [] by
          intro xs; simp [Store.ids,blank,holesFree],
        show ∀ xs, (blank f xs).retired = xs from fun _ => rfl,List.count_append] <;> omega
  have owners : t.books.Nodup := booksEq.nodup_iff.mpr apart
  refine ⟨?_,owners,?_,?_⟩
  · unfold Full.valid
    rw [books,books]
    exact ⟨Alias.blankTyped (s := t) rfl,booksEq.trans perm,owners,List.suffix_refl _⟩
  · simp [installed,State.roots,Entry.roots]
  intro i inside
  simp [installed,State.roots,Entry.roots] at inside
  simp [inside,Vacant,installed,blank,(Export.atLocal sel.opt).1]

theorem grant (issued : Export.Issued p a o args base j.output c) :
    c.isSome = o (base + j.output.draw) := by
  obtain ⟨_,_,_,_,result,_⟩ := issued
  cases c <;> split at result <;> first | contradiction | simp_all

def delivered (p : Schema.Program) (a : Interface) (o : Heap.Oracle) (f : Func)
    (j : Job) (args : List Full.Value) (base : Nat) : Post :=
  fun xs last => ∃ s c,
    home (installed f j.caller.dst s c) ∈ xs ∧
    Export.Issued p a o args base j.output c ∧ j.output.draw < j.count ∧
    s.data.next = base + j.count ∧ s.data.store.ids = [] ∧
    last = home (used f s c)

theorem earlier {xs : List Scope} {last t : Scope}
    (seen : delivered p a o f j args base xs last) :
    delivered p a o f j args base (t::xs) last := by
  obtain ⟨s,c,hit,more⟩ := seen
  exact ⟨s,c,List.mem_cons_of_mem _ hit,more⟩

#print axioms transfer
#print axioms grant
end Makoto.S1.HostReserve.Shared.Consume
