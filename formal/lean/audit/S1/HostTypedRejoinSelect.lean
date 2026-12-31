import HostTypedRejoin

/-! Recover the successful arm and its precise local from the fetched
    switch. The scheduler supplies the task identity, separately from
    the ordinary slots. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {cfg : Raw.Config C}
    {s : Calls.State} {tr : Spawn.Transfer} {h : Handle} {id i : Nat}
    {f : Func} {ty : Schema.Ty}

structure Slot (f : Func) (s : Calls.State) (i : Nat) (ty : Schema.Ty) : Prop where
  localAt : ∃ d, f.locals[i]? = some d ∧ d.ghost = false ∧ d.ty = ty
  later : f.params.length ≤ i
  free : i ∉ Spawn.reserved s
  empty : s.live.store.locals[i]? = some Raw.Full.empty

theorem available (ok : openSlot f s i ty = true) : Slot f s i ty := by
  simp only [openSlot,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨later,free⟩,localAt⟩,empty⟩ := ok
  exact ⟨localAt,later,fun mem => Bool.false_ne_true
    (free.symm.trans (List.contains_iff_mem.mpr mem)),empty⟩

structure Handles (f : Func) (s : Calls.State) (tr : Spawn.Transfer) (slot : Nat) : Prop where
  thread : .Thread ∈ f.effects
  distinct : slot ≠ tr.dst
  option : Slot f s tr.dst (.Option (.Task tr.fn.ret))
  task : Slot f s slot (.Task tr.fn.ret)

theorem locations (ok : handleSlots f s tr i = true) : Handles f s tr i := by
  simp only [handleSlots,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,available ok.1.2,available ok.2⟩

structure Aligned (cfg : Raw.Config C) (s : Calls.State) (tr : Spawn.Transfer) : Prop where
  live : cfg.live.fid = s.live.fid
  stack : cfg.saved.map (·.fid) = s.saved.map (·.fid)
  frame : s.live.fid = tr.parent.live.fid
  outer : s.saved.map (·.fid) = tr.parent.saved.map (·.fid)

theorem matched (ok : aligned cfg s tr = true) : Aligned cfg s tr := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

structure Selected (cur : Raw.Cursor C) (p : Schema.Program) (cfg : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) (number : Nat) (h : Handle) : Prop where
  id : h.id = number
  high : 1 < number
  owner : Aligned cfg s tr
  shape : Calls.shape p s = true
  slots : ∃ f, p.fns[s.live.fid]? = some f ∧ Handles f s tr h.slot
  fetch : ∃ block tail next site span yes no, cfg.live.stack = .block block :: tail ∧
    cur.fetch block = some (⟨.Switch (.Move tr.dst)
      [⟨.Bind 1 [some h.slot],yes⟩,⟨.None,no⟩],site,span⟩,next)
  command : Network.command cur p cfg = .ordinary

theorem selected (ok : select cur p cfg s tr id = some h) :
    Selected cur p cfg s tr id h := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨⟨high,frames⟩,shape⟩,f,fn,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i block tail top
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨kind,site,span⟩,next⟩,hit,ok⟩ := ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    beq_iff_eq] at ok
  obtain ⟨_,⟨rfl,valid⟩,rfl⟩ := ok
  exact ⟨rfl,high,matched frames,shape,⟨f,fn,locations valid⟩,
    ⟨block,tail,next,site,span,_,_,top,hit⟩,by simp [Network.command,top,hit,decode]⟩

#print axioms available
#print axioms locations
#print axioms matched
#print axioms selected
end Makoto.S1.Cooperative.Network.Typed.Rejoin
