import HostTypedRejoinLedger

/-! An accepted installation identifies the source instruction, updates
    precisely the declared local, and reconnects the two inventories. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {cfg : Raw.Config C}
    {s u : Calls.State} {tr : Spawn.Transfer} {h : Handle} {id dst : Nat} {out : Calls.Good}

structure Agreed (p : Schema.Program) (s : Calls.State) (tr : Spawn.Transfer)
    (out : Calls.Good) : Prop where
  shape : Calls.shape p s = true
  bound : Static.bounded p 64 tr.fn.ret = true
  live : out.value.live = true
  typed : fits p false 64 tr.fn.ret out.value = true
  cleared : Calls.engine.owned out.memory = []
  before : (Calls.engine.books s).Perm (Calls.engine.books tr.parent)
  worker : (out.value.owners ++ Calls.engine.gone out.memory).Perm
    (tr.args.flatMap Raw.Full.Value.owners)
  separate : (Calls.engine.books s ++ tr.args.flatMap Raw.Full.Value.owners).Nodup
  aliases : ∀ k ∈ tr.args.flatMap Raw.Full.Value.owners, k ∉ Spawn.aliases s

theorem agreement : agrees p s tr out = true ↔ Agreed p s tr out := by
  simp only [agrees,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨shape,bound⟩,live⟩,typed⟩,cleared⟩,before⟩,worker⟩,apart⟩,aliases⟩
    exact ⟨shape,bound,live,typed,cleared,before,worker,apart,fun i mem hit =>
      Bool.false_ne_true ((aliases i mem).symm.trans (List.contains_iff_mem.mpr hit))⟩
  intro ok
  refine ⟨⟨⟨⟨⟨⟨⟨⟨ok.shape,ok.bound⟩,ok.live⟩,ok.typed⟩,ok.cleared⟩,ok.before⟩,
    ok.worker⟩,ok.separate⟩,?_⟩
  intro k mem
  exact Bool.eq_false_iff.mpr fun seen => ok.aliases k mem (List.contains_iff_mem.mp seen)

structure Installed (p : Schema.Program) (s : Calls.State) (tr : Spawn.Transfer)
    (dst : Nat) (out : Calls.Good) (u : Calls.State) : Prop where
  update : u = write s dst out
  check : Agreed p s tr out
  shape : Calls.shape p u = true
  input : u.input = out.memory.input
  result : Calls.result s.live.views s.live.store out.value (some dst) =
    some {s.live.store with locals := u.live.store.locals}
  placed : u.live.store.locals[dst]? = some out.value
  others : ∀ i, i ≠ dst → u.live.store.locals[i]? = s.live.store.locals[i]?
  tags : u.tags = s.tags
  aliases : Spawn.aliases u = Spawn.aliases s
  owned : (Calls.engine.owned u).Perm (out.value.owners ++ Calls.engine.owned s)
  retired : Calls.engine.gone u = Calls.engine.gone out.memory ++ Calls.engine.gone s
  books : (Calls.engine.books u).Perm (Calls.engine.books tr.parent ++ tr.args.flatMap Raw.Full.Value.owners)
  distinct : (Calls.engine.books u).Nodup

theorem Site.install (site : Site cur p cfg s tr h id dst) (ok : Agreed p s tr out) :
    Installed p s tr dst out (write s dst out) := by
  obtain ⟨f,idx,_,slot⟩ := site.caller
  have fit := Static.hasFits ok.bound (Static.widen (h := true) (Static.fitsHas ok.typed))
  have books := slot.books out
  have split := books.trans (ok.before.append ok.worker)
  have distinct := (books.trans ((List.Perm.refl _).append ok.worker)).nodup_iff.mpr ok.separate
  exact ⟨rfl,ok,slot.typed idx ok.shape fit,rfl,slot.writable ok.live,slot.assigned out,
    fun _ => Rejoin.other,(slot.unchanged out).1,(slot.unchanged out).2,
    slot.owned out,gone s dst out,split,distinct⟩

theorem installed (ok : install cur p cfg s tr h id out = some u) :
    ∃ dst, Site cur p cfg s tr h id dst ∧ Installed p s tr dst out u := by
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨dst,source,_,check,rfl⟩ := ok
  have site := located source
  exact ⟨dst,site,site.install (agreement.mp check)⟩

#print axioms agreement
#print axioms Site.install
#print axioms installed
end Makoto.S1.Cooperative.Network.Typed.Rejoin
