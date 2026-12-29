import HostHeapSharedBoundary

/-! Recover the actual reply from the first history element, before
    the pending root is dropped. Compare it to the published typed
    declaration and discharge the source obligation at this reply. -/
namespace Makoto.S1.HostReserve.Shared
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def observed (s : State) : Option (Heap.Reply Full.Value) :=
  match s.cells with
  | [.pending 1 cell] => some (.allocated (cell.map (·.value)))
  | _ => none

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Route} {q : VC.Input}

theorem reply (ok : select p f a = some r) (idx : p.fns[q.fid]? = some f)
    (good : Static.Admissible p f q.args) (depth : 0 < q.budget.depth)
    (time : 3 ≤ q.budget.steps) (fuel : 3 ≤ q.fuel) (o : Heap.Oracle) :
    ∃ x out cut raw decl answer,
      q.args = [x] ∧ enter p a q o = .success out ∧ out.history.head? = some cut ∧
      Good cut ∧ observed cut = some answer ∧
      Heap.run o q.next (.sharedTryNew x) = some (answer,cut.data.next) ∧
      cut.data.next = q.next+1 ∧
      p.fns[r.callee]? = some raw ∧ Heap.Contracts.record a.ty a.spelling .SharedTryNew = some decl ∧
      raw.json = decl.json ∧ Heap.Contracts.Ensures decl (.sharedTryNew x) answer ∧
      (∀ Q, Heap.Contracts.Obligation decl (.sharedTryNew x) Q → Q answer) ∧
      out.memory.cells = [] ∧ out.memory.data.stock = cut.data.stock ∧
      out.memory.data.store.retired = cut.cells.flatMap Entry.ids ++ cut.data.store.retired := by
  obtain ⟨x,one,prep,fit,live,unique⟩ := prepared (selection ok).1 good
  let s := initial (data x) q.next q.fuel
  have valid : Good s := fresh unique q.next q.fuel
  have len : s.data.stock.length = q.fuel := List.length_range'
  obtain ⟨id,ids,stock⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (by omega : 0 < s.data.stock.length))
  have first : initial (data x) q.next q.fuel = start x q.next (id::ids) := by
    rw [← stock]
    rfl
  have init : Good (start x q.next (id::ids)) := first ▸ valid
  obtain ⟨_,_,ran⟩ := (execution (b := q.budget) (fid := q.fid) (o := o)
    ok fit live init q.fuel).resolve_right (by rintro ⟨h,_⟩; omega)
  let result : Heap.Reply Full.Value := .allocated (if o q.next then some x else none)
  have actual : Heap.run o q.next (.sharedTryNew x) = some (result,q.next+1) := by
    rw [Heap.run]
  obtain ⟨raw,decl,fn,spec,same,holds,_,all⟩ :=
    SharedHeap.contract (op := .sharedTryNew x) (selection ok).2.2.2 trivial actual
  let t := pending o x q.next id ids
  refine ⟨x,answer q.fid r o x q.next id ids,t,raw,decl,result,one,?_,rfl,
    (effectKept init (make (o := o) ok fit live)).1,?_,?_,?_,fn,spec,same,holds,all,rfl,?_,?_⟩
  · simp only [enter,Nat.ne_of_gt depth,if_false,idx,opening ok idx,prep,first]
    exact ran
  all_goals cases bit : o q.next <;>
    simp [observed,t,pending,bit,drawn,denied,result,start,answer,stop,data,Heap.run,
      Entry.ids,Cell.ids]

#print axioms reply

end Makoto.S1.HostReserve.Shared
