import HostHeapExportAllocate

/-! An unused option can be dropped in any order. In particular its
    payload can be retired while other options remain live. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {args : List Full.Value} {base d : Nat} {r z : Inventory} {s : State}
    {op : StmtKind} {site : Nat} {loc : Span}

theorem disposed (inv : Aligned p f a o args base r s) (on : d ∈ r.openCells.map Pending.dst)
    (typed : typedAt f d (.Option (.Shared a.ty)) = true) :
    ∃ t, effect p f a o s (.Drop ⟨d,[]⟩) = some t ∧ Aligned p f a o args base (release r d) t ∧
      s.data.store.retired <:+ t.data.store.retired ∧
      s.data.stock.length ≤ t.data.stock.length+1 := by
  obtain ⟨c,es,hit,more⟩ := inv.matched.pick on
  obtain ⟨ran,safe,_,_,paid,next,stock⟩ := dropped inv.good hit
  let t := remove s d (.pending d c) es
  refine ⟨t,?_,⟨safe,inv.left,more,next.trans inv.next⟩,?_,?_⟩
  · simpa [effect,typed,guard] using ran
  · rw [paid]
    exact List.suffix_append _ _
  rw [stock]
  omega

theorem progress (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Aligned p f a o args base r s) (stock : 0 < s.data.stock.length)
    (ok : transition p f a r op = some z) :
    ∃ t, effect p f a o s op = some t ∧ Aligned p f a o args base z t ∧
      s.data.store.retired <:+ t.data.store.retired ∧
      s.data.stock.length ≤ t.data.stock.length+1 ∧
      plan p {} ⟨op,site,loc⟩ = .next ∧
      (∀ arms v, op ≠ .Switch v arms) ∧ (∀ v, op ≠ .Return v) := by
  unfold transition at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  · obtain ⟨_,idx,_,⟨tag,linked⟩,_,⟨live,apart,fresh,typed⟩,rfl⟩ := ok
    obtain ⟨t,act,after,paid,enough⟩ := allocatedAt h good inv stock linked live apart fresh typed
    exact ⟨t,act,after,paid,enough,by simp [plan,Raw.invoke,idx,Calls.opBody tag],by simp,by simp⟩
  obtain ⟨_,⟨on,typed⟩,rfl⟩ := ok
  obtain ⟨t,act,after,paid,enough⟩ := disposed inv on typed
  exact ⟨t,act,after,paid,enough,rfl,by simp,by simp⟩

#print axioms disposed
#print axioms progress
end Makoto.S1.HostReserve.Shared.Export
