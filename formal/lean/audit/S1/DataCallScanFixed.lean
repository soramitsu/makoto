import DataCallStoreFixed
import DataCallScanGoals

namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace FixedSwap

theorem emit (bad : Bool) : Scan.emit (program bad) 1 0 0 (args bad) = some [site bad] := by
  change (rows (program bad) (caller bad) Generic.Published.builtin (site bad).sym (site bad).vector
    .SliceSwap (site bad).args).bind (fun ts => some [{site bad with required := ts}]) = _
  rw [generated]
  rfl

theorem declarations (bad : Bool) : Scan.declarations (program bad) := by
  rintro (_|_|i) g op fn kind need
  · cases fn
    change some HeapOp.SliceSwap = some op at kind
    cases kind
    exact ⟨_,_,_,Generic.Published.record,rfl,rfl⟩
  · cases fn; contradiction
  · simp [program] at fn

theorem asked [Meaning] : ∀ q ∈ Scan.questions (site false), q.Valid (program false) := by
  intro q mem
  obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,f,g,fn,tag,ok⟩ := checked.valid
  cases fn
  cases tag
  exact (ok .SliceSwap rfl rfl).2.2 _ hit

theorem fail [Meaning] : ¬ ∀ q ∈ Scan.questions (site true), q.Valid (program true) := by
  intro valid
  exact invalid (Scan.certified (declarations true) (emit true) (List.mem_singleton_self _) valid)

theorem scanned (bad : Bool) : Scan.scan (program bad) = some [site bad] := by
  change (Scan.emit (program bad) 1 0 0 (args bad)).bind (fun l => some (l ++ [])) = _
  rw [emit]
  rfl

theorem verified [Meaning] : Scan.All (program false) := by
  refine (Scan.all_iff (scanned false)).mpr ?_
  intro a mem
  cases List.mem_singleton.mp mem
  exact asked

theorem falseBound [Meaning] : ¬ Scan.All (program true) := by
  intro all
  exact fail ((Scan.all_iff (scanned true)).mp all _ (List.mem_singleton_self _))

#print axioms emit
#print axioms declarations
#print axioms asked
#print axioms fail
#print axioms scanned
#print axioms verified
#print axioms falseBound
end FixedSwap
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
