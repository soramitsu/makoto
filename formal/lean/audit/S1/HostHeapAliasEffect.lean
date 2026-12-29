import HostHeapSharedContract

/-! Track the local handles of a single shared cell. Clone leaves the
    supply and oracle untouched. The last drop retires the cell and
    the owners of its payload exactly once. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def nextSlots (p : Schema.Program) (f : Func) (a : Interface) (slots : List Nat) :
    StmtKind → Option (List Nat)
  | .Call (some d) (.Fn i) [.Shared ⟨j,[]⟩] [] => do
    let g ← p.fns[i]?
    guard (Calls.opOf g = some .SharedClone ∧ linkedOp p a i .SharedClone = true)
    guard (j ∈ slots ∧ d ∉ slots ∧ d < f.locals.length)
    guard (typedAt f j (.Shared a.ty) && typedAt f d (.Shared a.ty))
    return d::slots
  | .Let d (.Use (.Move j)) => do
    guard (j ∈ slots ∧ d ∉ slots ∧ d < f.locals.length)
    guard (typedAt f j (.Shared a.ty) && typedAt f d (.Shared a.ty))
    return d::slots.erase j
  | .Drop ⟨j,[]⟩ => do
    guard (j ∈ slots ∧ typedAt f j (.Shared a.ty) = true)
    return slots.erase j
  | _ => none

def scan (p : Schema.Program) (f : Func) (a : Interface) : List Nat → Block → Bool
  | slots,[] => slots.isEmpty
  | slots,x::rest => (nextSlots p f a slots x.kind).any fun ns => scan p f a ns rest

def blank (f : Func) (paid : List Nat := []) : Store :=
  ⟨List.replicate f.locals.length empty,paid,[]⟩

def ended (f : Func) (paid : List Nat) (n : Nat) (ids : List Nat) : State :=
  ⟨⟨blank f paid,n+1,ids⟩,[]⟩

def handles (f : Func) (cell : Cell) (n : Nat) (ids : List Nat) : List Nat → State
  | [] => ended f cell.ids n ids
  | j::slots => ⟨⟨blank f,n+1,ids⟩,[.active j slots cell]⟩

variable {p : Schema.Program} {f : Func} {a : Interface} {op : StmtKind}
    {slots out : List Nat} {cell : Cell} {n : Nat} {ids : List Nat}

theorem view :
    (handles f cell n ids slots).roots = slots ∧
    (handles f cell n ids slots).data.store.retired = (if slots.isEmpty then cell.ids else []) ∧
    (handles f cell n ids slots).data.next = n+1 ∧
    (handles f cell n ids slots).data.stock = ids ∧
    (handles f cell n ids slots).data.store.locals = (blank f).locals := by
  cases slots <;> simp [handles,ended,blank,State.roots,Entry.roots]

private theorem active (ok : nextSlots p f a slots op = some out) : slots ≠ [] := by
  rintro rfl
  unfold nextSlots at ok
  split at ok <;> simp [Option.bind_eq_some_iff,Static.guarded] at ok

private theorem opened {j d : Nat} (off : d ∉ j::slots) (small : d < f.locals.length) :
    SharedHeap.free (handles f cell n ids (j::slots)) d = true := by
  simp [SharedHeap.free,view.1,view.2.2.2.2,blank,small,off,
    Full.empty,Value.kind,Value.children]

private theorem hit {j i : Nat} (on : i ∈ j::slots) :
    SharedHeap.pick i (handles f cell n ids (j::slots)).cells = some (.active j slots cell,[]) := by
  simp [handles,SharedHeap.pick,Entry.roots,on]

theorem progress (ok : nextSlots p f a slots op = some out)
    (fit : fits p false 64 a.ty cell.value = true) (o : Heap.Oracle) (site : Nat) (sp : Span) :
    effect p f a o (handles f cell n ids slots) op = some (handles f cell n ids out) ∧
    plan p {} ⟨op,site,sp⟩ = .next ∧ locking ⟨op,site,sp⟩ = false ∧
    (∀ arms v, op ≠ .Switch v arms) ∧ (∀ v, op ≠ .Return v) ∧
    (handles f cell n ids slots).data.store.retired = [] := by
  obtain ⟨j,js,rfl⟩ := List.exists_cons_of_ne_nil (active ok)
  unfold nextSlots at ok
  split at ok <;> try contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Bool.and_eq_true,Option.some.injEq] at ok
    obtain ⟨g,fn,_,⟨op,linked⟩,_,⟨on,off,short⟩,_,⟨src,dst⟩,rfl⟩ := ok
    refine ⟨?_,?_,rfl,by simp,by simp,rfl⟩
    · simp [effect,linked,src,dst,hit on,fit,alias,opened off short,guard,Heap.run]
      rfl
    · simp [plan,invoke,fn,Calls.opBody op]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Bool.and_eq_true,Option.some.injEq] at ok
    obtain ⟨_,⟨on,off,short⟩,_,⟨src,dst⟩,rfl⟩ := ok
    refine ⟨?_,rfl,rfl,by simp,by simp,rfl⟩
    simp [effect,src,dst,hit on,move,opened off short,guard]
    rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,⟨on,src⟩,rfl⟩ := ok
    refine ⟨?_,rfl,rfl,by simp,by simp,rfl⟩
    rename_i k _
    simp [effect,src,drop,hit on,remove,SharedHeap.rest,guard]
    cases (j::js).erase k with
    | nil => simp [handles,ended,retire,blank,Entry.ids]
    | cons => rfl

#print axioms view
#print axioms progress

end Makoto.S1.HostReserve.Shared.Alias
