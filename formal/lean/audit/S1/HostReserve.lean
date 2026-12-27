import HostBoxEntry

/-! Read vec_try_reserve from the active activation. The first operand
    must be a whole writable local vector, including an exclusive
    parameter. Use the ordinary scalar reader and the declared element
    type for the second operand and element stride. -/
namespace Makoto.S1.HostReserve
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Cases of the interpreter's 64-bit layouts. Unsupported representations
    leave the operation unavailable. -/
def stride : Schema.Ty → Option Nat
  | .Unit | .Bool => some 1
  | .Int t => some (Raw.Data.bits t / 8)
  | .Box _ | .Option (.Box _) => some 8
  | .Vec _ => some 24
  | _ => none

def signature (p : Schema.Program) (f g : Func) (t : Schema.Ty) : Bool :=
  match g.params,g.locals with
  | [⟨0,.RefMut⟩,⟨1,.Value⟩],[a,b] =>
    decide (Calls.opOf g = some .VecTryReserve ∧ g.name.modName = "@builtin" ∧ g.isPublic = true ∧
      a.ghost = false ∧ b.ghost = false ∧ a.isMutable = false ∧ b.isMutable = false ∧
      a.ty = .Vec t ∧ b.ty = .Int .Usize ∧ g.ret = .Bool ∧ g.requires = [] ∧
      g.effects = [.Alloc] ∧ Effect.Alloc ∈ f.effects ∧ Calls.declared p g = true)
  | _,_ => false

def marked (p : Schema.Program) : StmtKind → Bool
  | .Call _ (.Fn i) _ _ =>
    match p.fns[i]?.bind (·.intrinsic) with
    | some (.Heap .VecTryReserve) => true
    | _ => false
  | _ => false

def destination (f : Func) (dst : Nat) : Bool :=
  match f.locals[dst]? with
  | some ⟨.Temp _,.Bool,false,false,_⟩ => !(f.params.any (·.localId == dst))
  | _ => false

def vacant (s : Store) (dst : Nat) : Bool :=
  match s.locals[dst]? with
  | some (.node .hole []) | some (.node (.bit _) []) => true
  | _ => false

structure Site where
  root : Nat
  dst : Nat
  old : Option Nat
  vector : Heap.Vec Raw.Full.Value
  n : Nat
  width : Nat
  element : Schema.Ty

def kind (dst i j : Nat) (o : Schema.Operand) : StmtKind :=
  .Call (some dst) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] []

def Site.value (a : Site) (id : Option Nat) (cap : Nat) : Raw.Full.Value :=
  .node (.vec id cap) a.vector.elems

def Site.request (a : Site) : Heap.Call Raw.Full.Value :=
  .vecTryReserve a.vector a.n a.width

def getType (f : Func) (j : Nat) : Option Schema.Ty := do
  let decl ← f.locals[j]?
  let .Vec ty := decl.ty | none
  return ty

def prepare (p : Schema.Program) (m : Calls.State) : StmtKind → Option Site
  | .Call (some dst) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [] => do
    let f ← p.fns[m.live.fid]?
    let g ← p.fns[i]?
    let ty ← getType f j
    let width ← stride ty
    guard (signature p f g ty)
    let s := m.live.store
    guard (j ≠ dst ∧ mutableRoot f j ∧ destination f dst ∧ vacant s dst ∧
      HostLive.clear s dst (some j) ∧ HostBox.clear m (kind dst i j o))
    let .node (.vec old cap) xs ← s.locals[j]? | none
    guard ((old.isSome = decide (0 < cap)) ∧ xs.length ≤ cap ∧ cap ≤ Heap.usizeMax ∧
      fits p false 64 (.Vec ty) (.node (.vec old cap) xs))
    let .scalar .Usize z ← readArg p f s (.Value o) | none
    return ⟨j,dst,old,⟨xs,cap⟩,z.toNat,width,ty⟩
  | _ => none

variable {p : Schema.Program} {m : Calls.State} {a : Site} {k : StmtKind}

/-- Evidence recovered from the dynamic check, independent of the
    subsequent outcome of the allocation oracle. -/
structure Ready (p : Schema.Program) (m : Calls.State) (k : StmtKind) (a : Site) : Prop where
  caller : ∃ f i g o, k = kind a.dst i a.root o ∧ p.fns[m.live.fid]? = some f ∧
    p.fns[i]? = some g ∧ signature p f g a.element = true ∧ mutableRoot f a.root = true ∧
    getType f a.root = some a.element ∧ destination f a.dst = true ∧
    readOperand m.live.store o = some (number a.n .Usize,m.live.store)
  tag : marked p k = true
  width : stride a.element = some a.width
  pre : Heap.Pre a.request
  source : m.live.store.locals[a.root]? = some (a.value a.old a.vector.cap)
  complete : fits p false 64 (.Vec a.element) (a.value a.old a.vector.cap) = true
  old : a.old.isSome = decide (0 < a.vector.cap)
  blank : ∃ v, m.live.store.locals[a.dst]? = some v ∧ v.owners = []
  separate : a.root ≠ a.dst
  tickets : HostLive.clear m.live.store a.dst (some a.root) = true
  views : ∀ j ∈ m.live.views, j ≠ a.root ∧ j ≠ a.dst

private theorem free {s : Store} {dst : Nat} (ok : vacant s dst = true) :
    ∃ v, s.locals[dst]? = some v ∧ v.owners = [] := by
  unfold vacant at ok
  split at ok <;> try contradiction
  all_goals exact ⟨_,by assumption,by simp [Raw.Full.Value.owners,Kind.owns]⟩

theorem bodyless {f g : Func} {ty : Schema.Ty} (ok : signature p f g ty = true) :
    g.intrinsic = some (.Heap .VecTryReserve) ∧ g.body = none ∧ g.effects = [.Alloc] ∧
      Schema.Effect.Alloc ∈ f.effects := by
  unfold signature at ok
  split at ok <;> try contradiction
  simp only [decide_eq_true_eq] at ok
  obtain ⟨op,_,_,_,_,_,_,_,_,_,_,fx,perm,_⟩ := ok
  refine ⟨?_,Calls.opBody op,fx,perm⟩
  unfold Calls.opOf at op
  split at op <;> try contradiction
  cases op
  assumption

theorem prepared (ok : prepare p m k = some a) : Ready p m k a := by
  unfold prepare at ok
  split at ok <;> try contradiction
  rename_i dst i j o
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨f,active,g,found,ty,decl,width,width',_,sig,_,⟨diff,mutable,place,base,check,quiet⟩,
    v,vec,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i old cap xs
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,⟨prior,size,bound,full⟩,scalar,read,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i z
  cases ok
  obtain ⟨good,operand,id,read,more⟩ := readScalar read
  cases id
  simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed] at good
  have nonnegative : 0 ≤ z := by omega
  have small : z.toNat ≤ Heap.usizeMax := by unfold Heap.usizeMax; omega
  refine ⟨⟨f,i,g,o,rfl,active,found,sig,mutable,decl,place,?_⟩,?_,width',
    ⟨⟨size,bound⟩,small⟩,vec,full,prior,free base,diff,check,?_⟩
  · simpa [Int.toNat_of_nonneg nonnegative] using read
  · simp [marked,found,(bodyless sig).1]
  · intro l view
    have away := Calls.outsideViews quiet l view
    simp only [kind,Calls.touched,Calls.claimed,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,not_or] at away
    exact ⟨away.2.1,away.1⟩

#print axioms prepared
end Makoto.S1.HostReserve
