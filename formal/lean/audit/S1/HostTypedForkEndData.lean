import HostTypedForkEndLedger

/-! Data guarantees of a complete parent invocation. The parent's
    ordinary drive covers the continuation, while the complete control
    trace is supplied by the paired scheduler theorem. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {f : Func}
    {cfg mid last start : Raw.Config Raw.Window} {s t m : Calls.State}
    {tr : Spawn.Transfer} {h : Rejoin.Handle} {i n k j fid dst : Nat}
    {store : Store} {args : List Raw.Full.Value} {seed : Seed}
    {input : Calls.Oracle} {out worker : Calls.Good}


structure Ensures (p : Schema.Program) (fid : Nat) (f : Func) (args : List Raw.Full.Value)
    (b : Raw.Budget) (out : Calls.Good) (input : Calls.Oracle) : Prop where
  entry : ∃ c st, Calls.Begins p fid args b f c st ∧
    Raw.Full.final Calls.engine p f (Calls.boot f fid st b input) out.memory out.value ∧
    out.memory.tags = (Calls.boot f fid st b input).tags
  memory : out.memory = Calls.boot f fid out.memory.live.store b out.memory.input
  typed : Raw.Full.typed p f out.memory.live.store = true
  live : out.value.live = true
  result : fits p false 64 f.ret out.value = true
  views : ∀ k ∈ Calls.viewsOf f, out.memory.live.store.locals[k]? = args[k]?
  mutable : ∀ k ∈ Calls.mutsOf f, Calls.intact p f out.memory.live.store k = true
  clear : Calls.seen (Calls.viewsOf f ++ Calls.mutsOf f) 0 out.memory.live.store.locals = []
  owners : (out.value.owners ++ (out.memory.live.store.retired ++
    Calls.seen (Calls.viewsOf f) 0 out.memory.live.store.locals)).Perm
    (Calls.seen (Calls.viewsOf f) 0 args)
  unique : (out.value.owners ++ (out.memory.live.store.retired ++
    Calls.seen (Calls.viewsOf f) 0 out.memory.live.store.locals)).Nodup
  all : (out.value.owners ++ out.memory.live.store.inventory).Perm
    (args.flatMap Raw.Full.Value.owners)
  distinct : (out.value.owners ++ out.memory.live.store.inventory).Nodup
  paid : out.state.ticks ≤ b.steps
  stack : out.state.saved = []
  synced : Calls.Synced b out.state out.memory

theorem assembled
    (began : Calls.Begins p fid args b f start store)
    (frame : Frame (Calls.boot f fid store b input) out.memory)
    (correct : Raw.Full.final Calls.engine p f (Calls.boot f fid store b input) out.memory out.value)
    (control : out.state.saved = [] ∧ out.state.live.unlock = false ∧ out.state.ticks ≤ b.steps) :
    Ensures p fid f args b out input := by
  have ⟨shape,done,perm,unique,_⟩ := correct
  obtain ⟨saved,unlock,paid⟩ := control
  have first := began.2.2.2.2
  have inputs := (Calls.bootFirst (input := input) (fid := fid) (b := b) first).1
  simp only [Calls.engine,Calls.finish,Bool.and_eq_true,List.isEmpty_iff] at done
  obtain ⟨⟨⟨single,clear⟩,live⟩,rest⟩ := done
  obtain ⟨eq,views⟩ := Calls.onlyBottom frame.1 frame.2 single
  have typed : Raw.Full.typed p f out.memory.live.store = true := by
    rw [eq,Calls.bootShape began.2.1] at shape
    exact shape
  have clear : Calls.seen (Calls.viewsOf f ++ Calls.mutsOf f) 0 out.memory.live.store.locals = [] := by
    rw [eq] at clear
    simpa only [Calls.boot,Calls.mutsBack] using clear
  have ends : fits p false 64 f.ret out.value = true ∧
      ∀ k ∈ Calls.mutsOf f, Calls.intact p f out.memory.live.store k = true := by
    rw [eq] at rest
    simp only [Calls.boot,began.2.1,Bool.and_eq_true,List.all_eq_true] at rest
    exact ⟨rest.1,fun k mem => rest.2 (k,some ⟨k,[]⟩) (List.mem_map.mpr ⟨k,mem,rfl⟩)⟩
  have books : Calls.engine.held out.value ++ Calls.engine.books out.memory =
      out.value.owners ++ (out.memory.live.store.retired ++
        Calls.seen (Calls.viewsOf f) 0 out.memory.live.store.locals) := by
    rw [eq,Calls.bootBooks]
    simp [Calls.engine,Calls.boot]
  rw [books] at perm unique
  rw [inputs] at perm
  have full := allOwners first typed views perm
  have tags : out.memory.tags = (Calls.boot f fid store b input).tags := by
    have bottom := frame.1
    rw [eq] at bottom ⊢
    simp only [Calls.State.bottom,Calls.State.tags,Calls.State.acts,Calls.boot,
      List.map_cons,List.map_nil,List.getLast?_singleton,Option.some.injEq] at bottom ⊢
    rw [bottom]
  have synced : Calls.Synced b out.state out.memory := by
    refine ⟨by simp [saved,single],?_,unlock,by simp [saved]⟩
    rw [frame.2]
    exact (Calls.bootSynced began.1 began.2.2.1).2.1
  refine ⟨⟨start,store,began,correct,tags⟩,eq,typed,live,ends.1,?_,ends.2,clear,perm,unique,
    full.1,full.2,paid,saved,synced⟩
  intro k mem
  obtain ⟨init,count,_⟩ := Calls.prepared first
  obtain ⟨_,_,loc,_,rfl⟩ := Calls.paramsMem.mp mem
  have near := (List.getElem?_eq_some_iff.mp loc).choose
  rw [views _ mem,init]
  exact List.getElem?_append_left (by omega)

theorem Ensures.values (done : Ensures p fid f args b out input)
    (plain : ∀ q ∈ f.params, q.mode = .Value) :
    out.memory.live.store.ids = [] ∧
    (out.value.owners ++ out.memory.live.store.retired).Perm (args.flatMap Raw.Full.Value.owners) ∧
    (out.value.owners ++ out.memory.live.store.retired).Nodup := by
  have clear := done.clear
  rw [show Calls.viewsOf f = [] from Calls.noParams plain (by simp),
    show Calls.mutsOf f = [] from Calls.noParams plain (by simp)] at clear
  have empty : out.memory.live.store.ids = [] := by
    simpa only [List.append_nil,Calls.seenAll] using clear
  exact ⟨empty,by simpa [Store.inventory,empty] using done.all,
    by simpa [Store.inventory,empty] using done.distinct⟩

#print axioms assembled
#print axioms Ensures.values
end Makoto.S1.Cooperative.Network.Typed.Fork
