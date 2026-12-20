import LocalCSecondRemoveClaim

/-!
The caller passes the entire descriptor by value and reads the
registration identity. Both evaluation orders reach the same checks.
A zero identity requires both zero length and a null pointer.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Run count used)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCHash (load loadInserts)
open LocalCDispatch (image take takeRun takeInserts)
open LocalCReuse (idOf)
open LocalCTest (word)

def query (v : Visible) (xs : List Byte) (id : Nat) : Code :=
  let arg := LocalCRecord.decode xs
  if arg.len ≤ 8 ∧ arg.cap = arg.len then
    if id = 0 then
      if arg.len = 0 ∧ arg.ptr = 0 then .done () else .stop
    else claim v arg.ptr arg.len id
  else .stop

def checkBytes (v : Visible) (rev : Bool) :=
  if rev then load v 6992 8 fun id => take v 24 fun xs => query v xs id
  else take v 24 fun xs => load v 6992 8 (query v xs)

variable {v : Visible} {m u : Memory} {base a b rows r : Nat} {key : List Byte}

theorem queryInserts (v : Visible) (xs : List Byte) (id : Nat) :
    Inserts v (query v xs id) (query v xs id) := by
  simp only [query]
  split
  · split
    · split
      · exact .done
      · exact .stop
    · exact claimInserts ..
  · exact .stop

theorem checkedQuery (p : Policy) (rev : Bool) (s : Returned v m u base a b rows r key) :
    ∃ t, Run v p (checkBytes v rev) u t ∧ Claimed v u t key := by
  have stat := s.ready.registry.ids.counts.stat
  have obj : LocalCReuse.Object v u 0 base a 6992 24 key := s.ready.registry.left
  have fields : LocalCRecord.decode (image u 24) = ⟨a,key.length,key.length⟩ :=
    (LocalCRecord.fields u 24).trans obj.fields
  have check : ∃ t, Run v p (query v (image u 24) (idOf base key)) u t ∧ Claimed v u t key := by
    simp only [query,fields,obj.limit,and_self,if_true]
    by_cases nil : key = []
    · subst key
      have null := obj.place.null rfl
      subst a
      exact ⟨u,Run.skip,stat,fun _ _ => rfl,fun _ => rfl,fun ne => (ne rfl).elim⟩
    have current : word v u 864 8 = some 1 := by
      simpa only [count,used,if_neg nil,if_true] using s.ready.registry.ids.counts.live
    rw [idOf,if_neg nil,if_neg (Nat.succ_ne_zero _)]
    exact claimed p stat obj nil current
  obtain ⟨t,ran,w⟩ := check
  refine ⟨t,?_,w⟩
  cases rev
  · exact takeRun (k := fun xs => load v 6992 8 (query v xs))
      (stat.pub (by decide)) obj.header (fun xs => loadInserts (queryInserts v xs))
      (Run.read obj.identity (queryInserts v _) ran)
  · exact Run.read (k := fun id => take v 24 fun xs => query v xs id)
      obj.identity (fun id => takeInserts (fun xs => queryInserts v xs id))
      (takeRun (k := fun xs => query v xs (idOf base key)) (stat.pub (by decide))
        obj.header (fun xs => queryInserts v xs _) ran)

run_cmd do
  checkNativeProofAxioms ``queryInserts
  checkNativeProofAxioms ``checkedQuery

end NativeProof.LocalCSecond.Remove
