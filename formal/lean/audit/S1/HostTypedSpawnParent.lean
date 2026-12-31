import HostTypedSpawnChild

/-! Capture cannot move a borrowed local, invalidate a ticket, duplicate
    an owner in a suspended frame, or leave an alias in any live view. -/
namespace Makoto.S1.Cooperative.Network.Typed.Spawn
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Calls.State} {u t : Store} {tr : Transfer}
    {ops : List Schema.Operand} {args : List Raw.Full.Value}

structure Residual (p : Schema.Program) (s : Calls.State) (tr : Transfer) : Prop where
  exactRead : readAll s.live.store tr.ops = some (tr.args,tr.parent.live.store)
  update : tr.parent = after s tr.parent.live.store
  shape : Calls.shape p tr.parent = true
  tags : tr.parent.tags = s.tags
  retired : tr.parent.live.store.retired = s.live.store.retired
  tickets : tr.parent.live.store.tickets = s.live.store.tickets
  moved : ∀ i ∈ tr.ops.flatMap Calls.moved, tr.parent.live.store.locals[i]? = some Raw.Full.empty
  others : ∀ i, i ∉ tr.ops.flatMap Calls.moved →
    tr.parent.live.store.locals[i]? = s.live.store.locals[i]?
  preserved : ∀ i ∈ reserved s, tr.parent.live.store.locals[i]? = s.live.store.locals[i]?
  aliases : ∀ k ∈ tr.args.flatMap Raw.Full.Value.owners, k ∉ Spawn.aliases tr.parent
  owners : (Calls.engine.books tr.parent ++ tr.args.flatMap Raw.Full.Value.owners).Perm
    (Calls.engine.books s)
  distinct : (Calls.engine.books tr.parent ++ tr.args.flatMap Raw.Full.Value.owners).Nodup

theorem residue (before : Calls.shape p s = true) (prior : (Calls.engine.books s).Nodup)
    (read : readAll s.live.store tr.ops = some (tr.args,tr.parent.live.store))
    (change : tr.parent = after s tr.parent.live.store)
    (away : ∀ i ∈ tr.ops.flatMap Calls.moved, i ∉ reserved s)
    (apart : ∀ k ∈ tr.args.flatMap Raw.Full.Value.owners, k ∉ aliases s) :
    Residual p s tr := by
  have clear : ∀ i ∈ reserved s, i ∉ tr.ops.flatMap Calls.moved :=
    fun i mem hit => away i hit mem
  have views : ∀ i ∈ s.live.views, i ∉ tr.ops.flatMap Calls.moved :=
    fun i mem => clear i (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
  have leaves : ∀ a ∈ s.live.store.tickets, a.dst ∉ tr.ops.flatMap Calls.moved :=
    fun a mem => clear a.dst (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨a,mem,by simp⟩)))
  have seen : ∀ i ∈ s.live.views, tr.parent.live.store.locals[i]? = s.live.store.locals[i]? :=
    fun i mem => (Calls.operandsSame (views i mem) read).2
  have books := partition read views
  rw [← change] at books
  refine ⟨read,change,?_,?_,(operandsCount 0 read).2,tickets read leaves,
    fun _ => cleared read,fun _ no => (Calls.operandsSame no read).2,
    fun i mem => (Calls.operandsSame (clear i mem) read).2,?_,books,books.nodup_iff.mpr prior⟩
  · rw [change]
    exact shape before read
  · rw [change]
    simp only [Calls.State.tags,Calls.State.acts,after,List.map_cons,Calls.tagSame seen]
  · have same : aliases tr.parent = aliases s := by
      have shared := Calls.sharedSame (views := s.live.views) (n := 0) (width read)
        (fun i mem => seen i (by simpa using mem))
      rw [change]
      simp only [aliases,after,Calls.State.acts,List.flatMap_cons,shared]
    rw [same]
    exact apart

#print axioms residue
end Makoto.S1.Cooperative.Network.Typed.Spawn
