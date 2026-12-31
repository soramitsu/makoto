import HostHeapRelayControl

/-! Inspect a direct returning call. The private callee starts at slot
    zero and has exactly one result operand. The caller cannot name a
    live sibling as its destination. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Child where
  fn : Func
  code : Block
  x : Nat
  site : Nat
  loc : Span

def Child.ret (u : Child) : Stmt := ⟨.Return (some (.Move u.x)),u.site,u.loc⟩

def plain (f : Func) :=
  f.intrinsic.isNone && f.traitContract.isNone && f.contractCases.isEmpty &&
  f.decreases.isEmpty && f.requires.isEmpty && f.ensures.isEmpty

def follow (p : Schema.Program) (f : Func) (a : Interface) (slots : List Nat)
    (d i j : Nat) : Option Child := do
  guard (j ∈ slots ∧ d ∉ slots.erase j ∧ d < f.locals.length ∧
    typedAt f j (.Shared a.ty) = true ∧ typedAt f d (.Shared a.ty) = true)
  let g ← p.fns[i]?
  guard (plain g = true ∧ g.isPublic = false ∧ g.test = false ∧ p.entry ≠ some i ∧
    g.ret = .Shared a.ty ∧ g.effects = [] ∧ slotKinds 1 g.locals = true ∧
    typedAt g 0 (.Shared a.ty) = true ∧ 0 < g.locals.length)
  guard ((match g.params with | [⟨0,.Value⟩] => true | _ => false : Bool) = true)
  let body ← g.body
  let ⟨.Return (some (.Move x)),site,loc⟩::tail := body.reverse | none
  guard (x < g.locals.length ∧ typedAt g x (.Shared a.ty) = true)
  return ⟨g,tail.reverse,x,site,loc⟩

structure Checked (p : Schema.Program) (f : Func) (a : Interface) (slots : List Nat)
    (d i j : Nat) (u : Child) : Prop where
  on : j ∈ slots
  off : d ∉ slots.erase j
  small : d < f.locals.length
  source : typedAt f j (.Shared a.ty) = true
  destination : typedAt f d (.Shared a.ty) = true
  slot : p.fns[i]? = some u.fn
  confidential : u.fn.isPublic = false ∧ u.fn.test = false ∧ p.entry ≠ some i
  clean : plain u.fn = true
  params : u.fn.params = [⟨0,.Value⟩]
  result : u.fn.ret = .Shared a.ty
  first : typedAt u.fn 0 (.Shared a.ty) = true
  space : 0 < u.fn.locals.length
  last : u.x < u.fn.locals.length
  returned : typedAt u.fn u.x (.Shared a.ty) = true
  body : u.fn.body = some (u.code ++ [u.ret])

variable {p : Schema.Program} {f : Func} {a : Interface} {slots : List Nat}
    {d i j : Nat} {u : Child}

theorem checked (ok : follow p f a slots d i j = some u) : Checked p f a slots d i j u := by
  simp only [follow,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,⟨on,off,small,src,dst⟩,g,idx,_,⟨clean,hidden,test,noMain,ret,_,_,first,space⟩,
    _,params,body,fn,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i x site loc tail rev
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨last,returned⟩,rfl⟩ := ok
  refine ⟨on,off,small,src,dst,idx,⟨hidden,test,noMain⟩,clean,?_,ret,first,space,last,returned,?_⟩
  · split at params <;> first | contradiction | assumption
  change g.body = _
  rw [fn,← List.reverse_reverse body,rev,List.reverse_cons]
  rfl

/-- Both the child and the remainder of the caller must finish within
    the structural bound. The result counts charged steps and the maximum
    number of additional frames independently of that bound. -/
def scan (p : Schema.Program) (a : Interface) :
    Nat → Func → List Nat → Block → Option (List Nat × Nat × Nat)
  | 0,_,_,_ => none
  | _+1,_,slots,[] => some (slots,0,0)
  | k+1,f,slots,stmt::tail =>
    match route p stmt.kind with
    | none => do
      let ns ← nextSlots p f a slots stmt.kind
      let (out,n,h) ← scan p a k f ns tail
      return (out,n+1,h)
    | some (d,i,j) => do
      let u ← follow p f a slots d i j
      let (xs,n,h) ← scan p a k u.fn [0] u.code
      guard (xs = [u.x])
      let (out,m,r) ← scan p a k f (d::slots.erase j) tail
      return (out,n+2+m,max (h+1) r)

#print axioms checked
end Makoto.S1.HostReserve.Shared.Relay
