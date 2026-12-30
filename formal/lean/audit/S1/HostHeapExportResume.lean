import HostHeapExportCaller

/-! Import into a fresh, typed caller frame. Dropping that result is
    defined exactly once. It retires all remaining owners and consumes
    neither another draw nor a fresh name. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def receive (f : Func) (d : Nat) (out : Result) : State :=
  ⟨{out.memory.data with store := Alias.blank f out.memory.data.store.retired},
    [.pending d out.value]⟩

variable {p : Schema.Program} {a : Interface} {o : Heap.Oracle} {g : Func}
    {q : VC.Input} {out : Result} {d : Nat}

theorem received (split : Partition q out) (slot : typedAt g d (.Option (.Shared a.ty)) = true) :
    let s := receive g d out
    Good s ∧ s.books.Perm (original q) ∧ Full.typed p g s.data.store = true := by
  have perm : (receive g d out).books.Perm (owners out.value ++ out.memory.books) := by
    rw [split.2.2,List.perm_iff_count]
    intro id
    cases cell : out.value <;>
      simp [State.books,receive,cell,owners,Entry.ids,Alias.blank,Store.inventory,Store.ids,
        holesFree,List.count_append] <;> omega
  refine ⟨⟨perm.nodup_iff.mpr split.2.1,?_,?_⟩,perm.trans split.1,
    Alias.blankTyped (s := receive g d out) rfl⟩
  · simp [State.roots,receive,Entry.roots]
  intro i inside
  simp [State.roots,receive,Entry.roots] at inside
  simp [inside,Vacant,receive,Alias.blank,(atLocal slot).1]

theorem discarded (split : Partition q out) (slot : typedAt g d (.Option (.Shared a.ty)) = true)
    (program : Schema.Program) (oracle : Heap.Oracle) :
    let s := receive g d out
    Good s ∧ Full.typed program g s.data.store = true ∧
    ∃ t, effect program g a oracle s (.Drop ⟨d,[]⟩) = some t ∧
      Good t ∧ t.books.Perm (original q) ∧ Full.typed program g t.data.store = true ∧
      t.cells = [] ∧ t.data.store.retired = owners out.value ++ out.memory.data.store.retired ∧
      t.data.next = out.memory.data.next ∧ t.data.stock = out.memory.data.stock ∧
      effect program g a oracle t (.Drop ⟨d,[]⟩) = none := by
  let s := receive g d out
  have hit : SharedHeap.pick d s.cells = some (.pending d out.value,[]) := by
    simp [s,receive,SharedHeap.pick,Entry.roots]
  obtain ⟨ok,perm,typed⟩ := received (p := program) split slot
  obtain ⟨run,safe,kept,_⟩ := dropped ok hit
  let t := remove s d (.pending d out.value) []
  refine ⟨ok,typed,t,?_,safe,kept.trans perm,Alias.blankTyped (s := t) rfl,rfl,?_,rfl,rfl,?_⟩
  · simpa [effect,slot,guard,s] using run
  · cases cell : out.value <;> simp [t,s,receive,cell,remove,retire,Entry.ids,owners,Alias.blank]
  simp [effect,slot,guard,SharedHeap.drop,SharedHeap.pick,t,remove,retire]

#print axioms received
#print axioms discarded
end Makoto.S1.HostReserve.Shared.Export
