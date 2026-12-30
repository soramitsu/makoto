import HostHeapRelayFinish

/-! Recovery of the wrapper and its exact cost from decoded Core.
    The verifier binds the root allocation to its canonical declaration
    and requires the final set of live wrapper handles to be empty. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def check (p : Schema.Program) (f : Func) (a : Interface) (fuel : Nat) : Option (Body × Nat × Nat) := do
  guard (f.ret = .Unit ∧ plain f = true ∧ f.effects.contains .Alloc = true)
  guard ((match f.params with | [⟨0,.Value⟩] => true | _ => false : Bool) = true)
  guard (slotKinds 1 f.locals && Static.bounded p 64 a.ty && typedAt f 0 a.ty &&
    typedAt f 1 (.Option (.Shared a.ty)) && typedAt f 2 (.Shared a.ty))
  let r ← f.body.bind extract
  let g ← p.fns[r.callee]?
  guard (Calls.opOf g = some .SharedTryNew ∧ linkedOp p a r.callee .SharedTryNew = true)
  let (slots,n,h) ← scan p a fuel f [2] r.arm
  guard (slots = [])
  return (r,n,h)

structure Header (p : Schema.Program) (f : Func) (a : Interface) (r : Body) (fuel count depth : Nat) : Prop where
  ret : f.ret = .Unit
  alloc : f.effects.contains .Alloc = true
  params : f.params = [⟨0,.Value⟩]
  kinds : slotKinds 1 f.locals = true
  bound : Static.bounded p 64 a.ty = true
  payload : typedAt f 0 a.ty = true
  option : typedAt f 1 (.Option (.Shared a.ty)) = true
  handle : typedAt f 2 (.Shared a.ty) = true
  space : 3 ≤ f.locals.length
  fn : f.body = some r.code
  target : ∃ g, p.fns[r.callee]? = some g ∧ Calls.opOf g = some .SharedTryNew
  linked : linkedOp p a r.callee .SharedTryNew = true
  checked : scan p a fuel f [2] r.arm = some ([],count,depth)

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Body} {fuel count depth : Nat}
    {args : List Full.Value} {x : Full.Value}

theorem selected (ok : check p f a fuel = some (r,count,depth)) : Header p f a r fuel count depth := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,Prod.exists] at ok
  obtain ⟨_,⟨ret,_,eff⟩,_,params,_,⟨⟨⟨⟨kinds,bound⟩,payload⟩,opt⟩,handle⟩,
    _,⟨code,fn,body⟩,g,idx,_,⟨op,linked⟩,_,_,_,scanned,_,rfl,rfl,rfl,rfl⟩ := ok
  refine ⟨ret,eff,?_,kinds,bound,payload,opt,handle,?_,?_,⟨g,idx,op⟩,linked,scanned⟩
  · split at params <;> first | contradiction | assumption
  · simp only [typedAt,Option.any_eq_true] at handle
    obtain ⟨d,here,_⟩ := handle
    exact (List.getElem?_eq_some_iff.mp here).choose
  · unfold extract at body
    split at body <;> try contradiction
    cases body
    exact fn

theorem prepared (sel : Header p f a r fuel count depth) (valid : Static.Admissible p f args) :
    ∃ x, args = [x] ∧ Calls.prepare p f args = some (store f x) ∧
      fits p false 64 a.ty x = true ∧ x.live = true ∧ x.owners.Nodup := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (valid.count.trans (by rw [sel.params]; rfl))
  have input := sel.payload
  simp only [typedAt,Option.any_eq_true] at input
  obtain ⟨d,here,attr⟩ := input
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp attr).2
  have fit := valid.typed 0 x d rfl here
  rw [eq] at fit
  have wide : fits p true 64 a.ty x = true :=
    Static.hasFits sel.bound (Static.widen (Static.fitsHas fit))
  have yes := valid.live x (by simp)
  have ids : x.owners.Nodup := by simpa using valid.distinct
  refine ⟨x,rfl,?_,fit,yes,ids⟩
  have room := sel.space
  have shape : Full.typed p {f with params := [⟨0,.Value⟩]} (store f x) = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simp [store];omega
    · apply Static.zipAll.mpr
      intro i v u atV atD
      change f.locals[i]? = some u at atD
      cases i with
      | zero =>
        rw [here] at atD
        cases atD
        have val : v = x := (Option.some.inj atV).symm
        simpa only [val,eq] using wide
      | succ j =>
        change (List.replicate _ Full.empty)[j]? = some v at atV
        have val := List.eq_of_mem_replicate (List.mem_of_getElem? atV)
        subst v
        rfl
  have before : (store f x).inventory.Nodup := Alias.inventory.symm ▸ ids
  simp only [store] at shape before ⊢
  simp [Calls.prepare,Full.init,sel.params,sel.kinds,yes,shape,before,guard,
    show 1 ≤ f.locals.length by omega]

#print axioms selected
#print axioms prepared
end Makoto.S1.HostReserve.Shared.Relay
