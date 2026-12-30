import HostTypedRejoinSelect

/-! The selected local must be consumed by a by-value move into the
    bodyless join operation at this instruction. The return must go
    into a different, empty, unborrowed local of the result type. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {cfg : Raw.Config C}
    {s : Calls.State} {tr : Spawn.Transfer} {h : Handle} {id dst : Nat}
    {g : Func} {ty : Schema.Ty}

structure Signature (g : Func) (ty : Schema.Ty) : Prop where
  builtin : g.intrinsic = some (.Sync .TaskJoin)
  body : g.body = none
  params : g.params = [⟨0,.Value⟩]
  argument : ∃ origin span, g.locals = [⟨origin,.Task ty,false,false,span⟩]
  ret : g.ret = ty
  effects : g.effects = [.Thread]
  total : g.mayDiverge = false
  pre : g.requires = []

theorem declared (ok : signature g ty = true) : Signature g ty := by
  unfold signature at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',
    List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨rfl,ret⟩,effects⟩,total⟩,pre⟩ := ok
  exact ⟨by assumption,by assumption,by assumption,⟨_,_,by assumption⟩,ret,effects,total,pre⟩

structure Site (cur : Raw.Cursor C) (p : Schema.Program) (cfg : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) (h : Handle) (number dst : Nat) : Prop where
  id : h.id = number
  high : 1 < number
  owner : Aligned cfg s tr
  caller : ∃ f, p.fns[s.live.fid]? = some f ∧ Handles f s tr h.slot ∧ Slot f s dst tr.fn.ret
  other : dst ≠ h.slot ∧ dst ≠ tr.dst
  fetch : ∃ block tail next site span j g, cfg.live.stack = .block block :: tail ∧
    cur.fetch block = some (⟨.Call (some dst) (.Fn j) [.Value (.Move h.slot)] [],site,span⟩,next) ∧
    p.fns[j]? = some g ∧ Signature g tr.fn.ret
  command : Network.command cur p cfg = .sync .TaskJoin

theorem located (ok : destination cur p cfg s tr h id = some dst) :
    Site cur p cfg s tr h id dst := by
  simp only [destination,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨_,⟨⟨high,same⟩,frames⟩,f,fn,_,slots,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i block tail top
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨kind,site,span⟩,next⟩,hit,ok⟩ := ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨g,index,_,⟨⟨⟨⟨rfl,apart⟩,other⟩,sig⟩,slot⟩,rfl⟩ := ok
  have decl := declared sig
  exact ⟨same,high,matched frames,⟨f,fn,locations slots,available slot⟩,⟨apart,other⟩,
    ⟨block,tail,next,site,span,_,_,top,hit,index,decl⟩,
    by simp [Network.command,top,hit,decode,index,decl.body,decl.builtin]⟩

#print axioms declared
#print axioms located
end Makoto.S1.Cooperative.Network.Typed.Rejoin
