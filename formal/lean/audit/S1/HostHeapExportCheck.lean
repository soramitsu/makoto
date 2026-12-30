import HostHeapAliasContract

/-! Track every outstanding optional Shared result separately. The
    payload argument, the called declaration and the oracle position
    are kept with each option, including a denied request. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Pending where
  dst : Nat
  src : Nat
  callee : Nat
  draw : Nat

structure Inventory where
  unused : List Nat
  openCells : List Pending
  draws : Nat

def start (f : Func) : Inventory := ⟨List.range f.params.length,[],0⟩

def create (r : Inventory) (d i j : Nat) : Inventory :=
  ⟨r.unused.erase j,⟨d,j,i,r.draws⟩::r.openCells,r.draws+1⟩

def release (r : Inventory) (d : Nat) : Inventory :=
  {r with openCells := r.openCells.eraseP fun u => d == u.dst}

def make (d i j : Nat) : StmtKind := .Call (some d) (.Fn i) [.Value (.Move j)] []
def leave (d : Nat) : StmtKind := .Return (some (.Move d))

def transition (p : Schema.Program) (f : Func) (a : Interface) (r : Inventory) :
    StmtKind → Option Inventory
  | .Call (some d) (.Fn i) [.Value (.Move j)] [] => do
    let g ← p.fns[i]?
    guard (Calls.opOf g = some .SharedTryNew ∧ linkedOp p a i .SharedTryNew = true)
    guard (j ∈ r.unused ∧ d ∉ r.unused ∧ d ∉ r.openCells.map Pending.dst ∧
      typedAt f d (.Option (.Shared a.ty)) = true)
    return create r d i j
  | .Drop ⟨d,[]⟩ => do
    guard (d ∈ r.openCells.map Pending.dst ∧ typedAt f d (.Option (.Shared a.ty)) = true)
    return release r d
  | _ => none

def complete (f : Func) (a : Interface) (r : Inventory) :
    StmtKind → Option (Pending × Nat)
  | .Return (some (.Move d)) => do
    let [u] := r.openCells | none
    guard (r.unused = [] ∧ u.dst = d ∧ u.draw < r.draws ∧
      typedAt f d (.Option (.Shared a.ty)) = true)
    return (u,r.draws)
  | _ => none

def scan (p : Schema.Program) (f : Func) (a : Interface) :
    Inventory → Block → Option (Pending × Nat)
  | _,[] => none
  | r,stmt::tail =>
    if tail.isEmpty then complete f a r stmt.kind else do
      let t ← transition p f a r stmt.kind
      scan p f a t tail

def header (p : Schema.Program) (f : Func) (a : Interface) :=
  f.intrinsic.isNone && f.traitContract.isNone && f.contractCases.isEmpty &&
  f.decreases.isEmpty && f.requires.isEmpty && f.ensures.isEmpty &&
  f.effects.contains .Alloc && decide (f.ret = .Option (.Shared a.ty)) &&
  Static.bounded p 64 a.ty && slotKinds f.params.length f.locals &&
  decide (f.params.length ≤ f.locals.length) &&
  f.params.zipIdx.all fun (q,i) =>
    q.localId == i && decide (q.mode = ParamMode.Value) && typedAt f i a.ty

def check (p : Schema.Program) (f : Func) (a : Interface) : Option (Pending × Nat) := do
  guard (header p f a)
  let code ← f.body
  scan p f a (start f) code

structure Header (p : Schema.Program) (f : Func) (a : Interface) : Prop where
  alloc : f.effects.contains .Alloc = true
  ret : f.ret = .Option (.Shared a.ty)
  bounded : Static.bounded p 64 a.ty = true
  kinds : slotKinds f.params.length f.locals = true
  length : f.params.length ≤ f.locals.length
  params : (f.params.zipIdx.all fun (q,i) => q.localId == i && decide (q.mode = ParamMode.Value)) = true
  typed : ∀ i, i < f.params.length → typedAt f i a.ty = true

variable {p : Schema.Program} {f : Func} {a : Interface} {u : Pending} {n : Nat}

theorem checked (ok : check p f a = some (u,n)) :
    Header p f a ∧ ∃ code, f.body = some code ∧ scan p f a (start f) code = some (u,n) := by
  simp only [check,header,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨_,⟨⟨⟨⟨⟨⟨_,alloc⟩,ret⟩,bounded⟩,kinds⟩,length⟩,all⟩,body⟩ := ok
  refine ⟨⟨alloc,ret,bounded,kinds,length,List.all_eq_true.mpr ?_,?_⟩,body⟩
  · intro qi mem
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using (all qi mem).1
  intro i lt
  exact (all (f.params[i],i) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt))).2

#print axioms checked
end Makoto.S1.HostReserve.Shared.Export
