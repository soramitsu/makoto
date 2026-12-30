import HostHeapExportResume

/-! Read the actual call, switch and return, including their source
    sites. The callee must pass the export checker. Every argument
    is moved once, in parameter order. Both signatures and all alias
    operations in the populated arm must agree on the payload type. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

structure Caller where
  callee : Nat
  dst : Nat
  root : Nat
  args : List Schema.Arg
  init : Nat × Span
  test : Nat × Span
  ret : Nat × Span
  arm : Block

def Caller.send (r : Caller) : StmtKind := .Call (some r.dst) (.Fn r.callee) r.args []
def Caller.branch (r : Caller) : StmtKind :=
  .Switch (.Move r.dst) [⟨.Bind 1 [some r.root],r.arm⟩,⟨.None,[]⟩]

def Caller.code (r : Caller) : Block :=
  [⟨r.send,r.init.1,r.init.2⟩,⟨r.branch,r.test.1,r.test.2⟩,⟨.Return none,r.ret.1,r.ret.2⟩]

def extract : Block → Option Caller
  | [⟨.Call (some d) (.Fn i) args [],k,x⟩,
     ⟨.Switch (.Move j) [⟨.Bind 1 [some l],arm⟩,⟨.None,[]⟩],m,y⟩,
     ⟨.Return none,n,z⟩] => if j = d then some ⟨i,d,l,args,(k,x),(m,y),(n,z),arm⟩ else none
  | _ => none

def source : Schema.Arg → Option Nat
  | .Value (.Move j) => some j
  | _ => none

def forwarded (f : Func) (args : List Schema.Arg) :=
  args.mapM source == some (List.range f.params.length)

structure Job where
  caller : Caller
  fn : Func
  body : Block
  output : Export.Pending
  count : Nat

def check (p : Schema.Program) (a : Interface) (f : Func) : Option Job := do
  guard (f.intrinsic.isNone && f.traitContract.isNone && f.contractCases.isEmpty &&
    f.decreases.isEmpty && f.requires.isEmpty && f.ensures.isEmpty)
  guard (f.ret = .Unit ∧ f.effects.contains .Alloc = true)
  guard (slotKinds f.params.length f.locals ∧ f.params.length ≤ f.locals.length)
  guard (f.params.zipIdx.all fun (q,i) =>
    q.localId == i && decide (q.mode = ParamMode.Value) && typedAt f i a.ty)
  let r ← f.body.bind extract
  guard (forwarded f r.args ∧ typedAt f r.dst (.Option (.Shared a.ty)) ∧
    typedAt f r.root (.Shared a.ty) ∧ r.root ≠ r.dst)
  guard (Alias.scan p f a [r.root] r.arm)
  let g ← p.fns[r.callee]?
  guard (g.params.length = f.params.length ∧ g.effects.all (fun e => f.effects.contains e) = true)
  let code ← g.body
  let (u,n) ← Export.check p g a
  return ⟨r,g,code,u,n⟩

structure Checked (p : Schema.Program) (a : Interface) (f : Func) (j : Job) : Prop where
  ret : f.ret = .Unit
  kinds : slotKinds f.params.length f.locals = true
  length : f.params.length ≤ f.locals.length
  params : (f.params.zipIdx.all fun (q,i) =>
    q.localId == i && decide (q.mode = ParamMode.Value)) = true
  typed : ∀ i, i < f.params.length → typedAt f i a.ty = true
  code : f.body = some j.caller.code
  moved : forwarded f j.caller.args = true
  opt : typedAt f j.caller.dst (.Option (.Shared a.ty)) = true
  shared : typedAt f j.caller.root (.Shared a.ty) = true
  apart : j.caller.root ≠ j.caller.dst
  use : Alias.scan p f a [j.caller.root] j.caller.arm = true
  slot : p.fns[j.caller.callee]? = some j.fn
  same : j.fn.params.length = f.params.length
  found : j.fn.body = some j.body
  header : Export.Header p j.fn a
  scanned : Export.scan p j.fn a (Export.start j.fn) j.body = some (j.output,j.count)

theorem checked {p : Schema.Program} {a : Interface} {f : Func} {j : Job}
    (ok : check p a f = some j) : Checked p a f j := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,List.all_eq_true,Prod.exists] at ok
  obtain ⟨_,_,_,⟨ret,_⟩,_,⟨kinds,size⟩,_,all,r,⟨code,fn,ex⟩,_,⟨moves,opt,bind,neq⟩,
    _,arm,g,idx,_,⟨same,_⟩,body,found,u,n,test,rfl⟩ := ok
  obtain ⟨h,_,fnBody,scan⟩ := Export.checked test
  cases Option.some.inj (fnBody.symm.trans found)
  refine ⟨ret,kinds,size,List.all_eq_true.mpr ?_,?_,?_,moves,opt,bind,neq,arm,idx,same,found,h,scan⟩
  · intro qi mem
    simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.mp (all qi mem)).1
  · intro i lt
    exact (Bool.and_eq_true_iff.mp (all (f.params[i],i)
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)))).2
  unfold extract at ex
  split at ex <;> try contradiction
  split at ex <;> try contradiction
  rename_i equal
  subst_vars
  cases ex
  exact fn

#print axioms checked
end Makoto.S1.HostReserve.Shared.Consume
