import HostHeapAliasControl

/-! Check the two-arm optional match directly in the decoded body.
    The populated arm may contain any number of clone/move/drop
    operations provided the last alias is released before the join. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Body where
  callee : Nat
  init : Nat × Span
  branch : Nat × Span
  ret : Nat × Span
  arm : Block

def switchOp (arm : Block) : StmtKind :=
  .Switch (.Move 1) [⟨.Bind 1 [some 2],arm⟩,⟨.None,[]⟩]

def Body.code (b : Body) : Block :=
  [⟨request b.callee,b.init.1,b.init.2⟩,⟨switchOp b.arm,b.branch.1,b.branch.2⟩,
    ⟨.Return none,b.ret.1,b.ret.2⟩]

def extract : Block → Option Body
  | [⟨.Call (some 1) (.Fn i) [.Value (.Move 0)] [],m,x⟩,
      ⟨.Switch (.Move 1) [⟨.Bind 1 [some 2],arm⟩,⟨.None,[]⟩],j,y⟩,
      ⟨.Return none,t,z⟩] => some ⟨i,(m,x),(j,y),(t,z),arm⟩
  | _ => none

def acceptsBody (p : Schema.Program) (f : Func) (a : Interface) : Option Body := do
  guard (f.ret = .Unit ∧ f.intrinsic = none ∧ f.effects.contains .Alloc = true)
  guard ((match f.params with | [⟨0,.Value⟩] => true | _ => false : Bool) = true)
  guard (slotKinds 1 f.locals && Static.bounded p 64 a.ty && typedAt f 0 a.ty &&
    typedAt f 1 (.Option (.Shared a.ty)) && typedAt f 2 (.Shared a.ty))
  let r ← f.body.bind extract
  let g ← p.fns[r.callee]?
  guard (Calls.opOf g = some .SharedTryNew ∧ linkedOp p a r.callee .SharedTryNew = true)
  guard (scan p f a [2] r.arm)
  return r

structure Selected (p : Schema.Program) (f : Func) (a : Interface) (r : Body) : Prop where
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
  checked : scan p f a [2] r.arm = true

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Body}
    {args : List Full.Value} {x : Full.Value}

theorem selected (ok : acceptsBody p f a = some r) : Selected p f a r := by
  simp only [acceptsBody,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨_,⟨ret,_,eff⟩,_,params,_,⟨⟨⟨⟨kinds,bound⟩,payload⟩,opt⟩,handle⟩,
    _,⟨code,fn,body⟩,g,idx,_,⟨op,linked⟩,_,scanned,rfl⟩ := ok
  refine ⟨ret,eff,?_,kinds,bound,payload,opt,handle,?_,?_,⟨g,idx,op⟩,linked,scanned⟩
  · split at params <;> first | contradiction | assumption
  · simp only [typedAt,Option.any_eq_true] at handle
    obtain ⟨d,here,_⟩ := handle
    exact (List.getElem?_eq_some_iff.mp here).choose
  · unfold extract at body
    split at body <;> try contradiction
    cases body
    exact fn

def store (f : Func) (x : Full.Value) : Store :=
  ⟨x::List.replicate (f.locals.length-1) Full.empty,[],[]⟩

def beginState (f : Func) (x : Full.Value) (n : Nat) (ids : List Nat) : State :=
  ⟨⟨store f x,n,ids⟩,[]⟩

theorem inventory : (store f x).inventory = x.owners := by
  simp [store,Store.inventory,Store.ids,Full.empty,Value.owners,Kind.owns]

theorem prepared (sel : Selected p f a r) (valid : Static.Admissible p f args) :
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
  have before : (store f x).inventory.Nodup := inventory.symm ▸ ids
  simp only [store] at shape before ⊢
  simp [Calls.prepare,Full.init,sel.params,sel.kinds,yes,shape,before,guard,
    show 1 ≤ f.locals.length by omega]

theorem fresh (unique : x.owners.Nodup) (n count : Nat) :
    Good ⟨BoxOracle.initial (store f x) n count,[]⟩ := by
  have init : (store f x).inventory.Nodup := by rw [inventory];exact unique
  refine ⟨?_,by simp [State.roots],by simp [State.roots]⟩
  have good := BoxOracle.fresh init (fun _ => false) n count
  rw [BoxOracle.books] at good
  simpa only [State.books,List.flatMap_nil,List.append_nil] using good

#print axioms selected
#print axioms prepared
#print axioms fresh

end Makoto.S1.HostReserve.Shared.Alias
