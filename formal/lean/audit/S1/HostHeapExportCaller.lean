import HostHeapExportEntry

/-! The caller receives the result, retired owners and unused supply as
    a disjoint partition of the original arguments and fresh names. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def original (q : VC.Input) :=
  let ids := q.args.flatMap Full.Value.owners
  ids ++ List.range' (ids.foldr Nat.max 0 + 1) q.fuel

def Partition (q : VC.Input) (out : Result) :=
  (owners out.value ++ out.memory.books).Perm (original q) ∧
  (owners out.value ++ out.memory.books).Nodup ∧
  out.memory.books = out.memory.data.store.retired ++ out.memory.data.stock

variable {bs : List UInt8} {p : Schema.Program} {a : Interface} {f : Func}
    {q : VC.Input} {code : Block} {o : Heap.Oracle} {u : Pending} {count : Nat}

theorem success (ok : verify bs a = some p) (idx : p.fns[q.fid]? = some f)
    (fn : f.body = some code) (good : Static.Admissible p f q.args)
    (depth : 0 < q.budget.depth) (time : code.length ≤ q.budget.steps)
    (room : code.length ≤ q.fuel) (oracle : Heap.Oracle) :
    ∃ label n out,
      check p f a = some (label,n) ∧ entry bs a q oracle = .success out ∧
      Final p f a oracle q.args q.next label n out ∧ Partition q out := by
  obtain ⟨label,n,test,safe⟩ := (fromBytes ok).2 q.fid f code idx fn
  have ran := safe q rfl good oracle
  unfold Safe at ran
  cases done : entry bs a q oracle with
  | rejected why i j =>
    rw [done] at ran
    rcases ran.2 with h|h|h <;> omega
  | success out =>
    rw [done] at ran
    obtain ⟨correct,_,_,post⟩ := ran
    have fin := correct.2.2.2.1
    have perm := fin.2.2.1
    have unique := fin.2.2.2.1
    rw [books,books] at perm
    rw [books] at unique
    refine ⟨label,n,out,test,rfl,post,?_,unique,?_⟩
    · simpa only [engine,State.books,initial,BoxOracle.initial,inventory,List.flatMap_nil,
        List.append_nil,original] using perm
    simp [State.books,post.2.2.2.1,Store.inventory,post.2.2.1]

#print axioms success
end Makoto.S1.HostReserve.Shared.Export
