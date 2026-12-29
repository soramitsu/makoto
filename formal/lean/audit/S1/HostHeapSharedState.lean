import SharedHeapCore
import HostHeapAcrossPackage

/-! A wrapper consumes one owned payload with shared_try_new. The
    compiler drops the unobserved optional before the unit return.
    Compare the full intrinsic record, including its source contract. -/
namespace Makoto.S1.HostReserve.Shared
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Route where
  callee : Nat
  make : Nat × Span
  release : Nat × Span
  leave : Nat × Span

def request (i : Nat) : StmtKind := .Call (some 1) (.Fn i) [.Value (.Move 0)] []
def dispose : StmtKind := .Drop ⟨1,[]⟩

def Route.code (r : Route) : Block :=
  [⟨request r.callee,r.make.1,r.make.2⟩,⟨dispose,r.release.1,r.release.2⟩,
   ⟨.Return none,r.leave.1,r.leave.2⟩]

def route : Block → Option Route
  | [⟨.Call (some 1) (.Fn i) [.Value (.Move 0)] [],m,x⟩,⟨.Drop ⟨1,[]⟩,d,y⟩,
      ⟨.Return none,t,z⟩] => some ⟨i,(m,x),(d,y),(t,z)⟩
  | _ => none

def signature (p : Schema.Program) (f : Func) (a : Interface) : Bool :=
  match f.params,f.locals with
  | [⟨0,.Value⟩],[u,v] =>
    decide (f.ret = .Unit ∧ f.intrinsic = none ∧ u.ghost = false ∧ u.ty = a.ty ∧
      v.ghost = false ∧ v.ty = .Option (.Shared a.ty)) &&
      f.effects.contains .Alloc && Static.bounded p 64 a.ty
  | _,_ => false

def select (p : Schema.Program) (f : Func) (a : Interface) : Option Route := do
  guard (signature p f a)
  let r ← f.body.bind route
  let g ← p.fns[r.callee]?
  guard (Calls.opOf g = some .SharedTryNew ∧ linkedOp p a r.callee .SharedTryNew = true)
  return r

def data (v : Full.Value) (paid : List Nat := []) : Store := ⟨[v,empty],paid,[]⟩
def start (v : Full.Value) (next : Nat) (stock : List Nat) : State :=
  ⟨⟨data v,next,stock⟩,[]⟩

def pending (o : Heap.Oracle) (x : Full.Value) (n id : Nat) (ids : List Nat) : State :=
  let s := start x n (id::ids)
  if o n then drawn s 1 x (data empty) id ids else denied s 1 x (data empty)

def stop (o : Heap.Oracle) (x : Full.Value) (n id : Nat) (ids : List Nat) : State :=
  let paid := if o n then id::x.owners else x.owners
  ⟨⟨data empty paid,n+1,if o n then ids else id::ids⟩,[]⟩

variable {p : Schema.Program} {f : Func} {a : Interface} {r : Route}
    {args : List Full.Value} {x : Full.Value}

theorem selection (ok : select p f a = some r) :
    signature p f a = true ∧ f.body = some r.code ∧
    (∃ g, p.fns[r.callee]? = some g ∧ Calls.opOf g = some .SharedTryNew) ∧
    linkedOp p a r.callee .SharedTryNew = true := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,sig',_,⟨code,fn,shape⟩,g,idx,_,⟨op,linked⟩,rfl⟩ := ok
  refine ⟨sig',?_,⟨g,idx,op⟩,linked⟩
  unfold route at shape
  split at shape <;> try contradiction
  cases shape
  exact fn

theorem parts (ok : signature p f a = true) :
    f.ret = .Unit ∧ f.effects.contains .Alloc = true ∧
    typedAt f 1 (.Option (.Shared a.ty)) = true ∧ f.locals.length = 2 := by
  unfold signature at ok
  split at ok <;> try contradiction
  rename_i u v _ fields
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ret,_,_,_,plain,ty⟩,eff⟩,_⟩ := ok
  exact ⟨ret,eff,by simp [typedAt,fields,plain,ty],by simp [fields]⟩

theorem prepared (ok : signature p f a = true) (valid : Static.Admissible p f args) :
    ∃ x, args = [x] ∧ Calls.prepare p f args = some (data x) ∧
      fits p false 64 a.ty x = true ∧ x.live = true ∧ x.owners.Nodup := by
  unfold signature at ok
  split at ok <;> try contradiction
  rename_i u v ps fields
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,_,ung,ty,vng,_⟩,_⟩,bounded⟩ := ok
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (valid.count.trans (by rw [ps]; rfl))
  have fit := valid.typed 0 x u rfl (by rw [fields]; rfl)
  rw [ty] at fit
  have wide : fits p true 64 a.ty x = true :=
    Static.hasFits bounded (Static.widen (Static.fitsHas fit))
  have yes := valid.live x (by simp)
  have ids : x.owners.Nodup := by simpa using valid.distinct
  refine ⟨x,rfl,?_,fit,yes,ids⟩
  have plain : slotKinds 1 f.locals = true := slotKindsPlain (by simp [fields,ung,vng])
  simp only [fields] at plain
  simp [Calls.prepare,Full.init,ps,fields,plain,yes,Full.typed,ty,wide,Full.empty,Full.fits,
    Store.inventory,Store.ids,Full.Value.owners,Kind.owns,ids,guard,data]

theorem fresh (unique : x.owners.Nodup) (n count : Nat) :
    Good ⟨BoxOracle.initial (data x) n count,[]⟩ := by
  have init : (data x).inventory.Nodup := by
    simp [data,Store.inventory,Store.ids,Full.empty,Full.Value.owners,Kind.owns,unique]
  refine ⟨?_,by simp [State.roots],by simp [State.roots]⟩
  have good := BoxOracle.fresh init (fun _ => false) n count
  rw [BoxOracle.books] at good
  simpa only [State.books,List.flatMap_nil,List.append_nil] using good

#print axioms selection
#print axioms prepared
#print axioms fresh

end Makoto.S1.HostReserve.Shared
