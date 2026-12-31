import HostTypedSpawnParent

/-! Connect the exact fetched operand list, call stack, destination and
    callee to the two typed stores used for spawning. -/
namespace Makoto.S1.Cooperative.Network.Typed.Spawn
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192

variable {C : Type} {p : Schema.Program} {s : Calls.State} {tr : Transfer}
    {ops : List Schema.Operand} {dst fid : Nat} {cur : Raw.Cursor C} {cfg : Raw.Config C}

structure Captured (p : Schema.Program) (s : Calls.State) (tr : Transfer) : Prop where
  caller : ∃ f d, p.fns[s.live.fid]? = some f ∧ f.locals[tr.dst]? = some d ∧
    f.params.length ≤ tr.dst ∧ d.ghost = false ∧ d.ty = .Option (.Task tr.fn.ret) ∧
    .Thread ∈ f.effects ∧ .Alloc ∈ f.effects ∧ tr.fn.effects ⊆ f.effects ∧
    tr.ops.mapM (sourceType p f) = some ((tr.fn.locals.take tr.fn.params.length).map (·.ty))
  index : p.fns[tr.fid]? = some tr.fn
  body : tr.fn.body = some tr.code
  intrinsic : tr.fn.intrinsic = none
  child : Child p tr.fid tr.fn tr.args tr.child
  parent : Residual p s tr
  fresh : tr.dst ∉ reserved s ∧ s.live.store.locals[tr.dst]? = some Raw.Full.empty ∧
    tr.parent.live.store.locals[tr.dst]? = some Raw.Full.empty
  free : ∀ i ∈ tr.ops.flatMap Calls.moved, i ∉ reserved s
  before : Calls.shape p s = true ∧ (Calls.engine.books s).Nodup

theorem captured (ok : capture p s dst fid ops = some tr) :
    tr.dst = dst ∧ tr.fid = fid ∧ tr.ops = ops ∧ Captured p s tr := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨f,caller,g,idx,body,fn,_,prior,_,pass,args,t,read,_,clear,u,init,rfl⟩ := ok
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Option.isNone_iff_eq_none,Option.any_eq_true, Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨thread,alloc⟩,effects⟩,intrinsic⟩,decl⟩,types⟩,away⟩,dstClear⟩,high⟩,
    ⟨d,atDst,real,ty⟩⟩,empty⟩ := pass
  simp only [Bool.and_eq_true,decide_eq_true_eq] at prior
  have separate : ∀ i ∈ dst :: ops.flatMap Calls.moved, i ∉ reserved s :=
    fun i mem hit => Bool.false_ne_true ((away i mem).symm.trans (List.contains_iff_mem.mpr hit))
  have free : ∀ i ∈ ops.flatMap Calls.moved, i ∉ reserved s :=
    fun i mem => separate i (List.mem_cons_of_mem _ mem)
  have apart : ∀ k ∈ args.flatMap Raw.Full.Value.owners, k ∉ aliases s := by
    simp only [List.all_eq_true,Bool.not_eq_true'] at clear
    exact fun k mem hit => Bool.false_ne_true
      ((clear k mem).symm.trans (List.contains_iff_mem.mpr hit))
  refine ⟨rfl,rfl,rfl,⟨f,d,caller,atDst,high,real,ty,List.contains_iff_mem.mp thread,
    List.contains_iff_mem.mp alloc,
    fun _ h => List.contains_iff_mem.mp (effects _ h),types⟩,idx,fn,intrinsic,child idx decl init,
    residue prior.1 prior.2 read rfl free apart,⟨separate dst (by simp),empty,?_⟩,free,prior⟩
  exact (Calls.operandsSame dstClear read).2.trans empty

structure Site (cur : Raw.Cursor C) (p : Schema.Program) (cfg : Raw.Config C)
    (s : Calls.State) (tr : Transfer) : Prop extends Captured p s tr where
  live : cfg.live.fid = s.live.fid
  saved : cfg.saved.map (·.fid) = s.saved.map (·.fid)
  fetch : ∃ block tail next site span, cfg.live.stack = .block block :: tail ∧
    cur.fetch block = some (⟨.Spawn tr.dst tr.fid tr.ops,site,span⟩,next)
  command : Network.command cur p cfg = .spawn tr.fid

theorem checked (ok : atSite cur p cfg s = some tr) : Site cur p cfg s tr := by
  simp only [atSite,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,⟨live,saved⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i block tail top
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨kind,site,span⟩,next⟩,hit,ok⟩ := ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,rfl,rfl,h⟩ := captured ok
  exact ⟨h,live,saved,⟨block,tail,next,site,span,top,hit⟩,
    by simp [Network.command,top,hit,decode]⟩

#print axioms captured
#print axioms checked
end Makoto.S1.Cooperative.Network.Typed.Spawn
