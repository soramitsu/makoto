import HostFlowDynamicPushReplay

/-! Require canonical bodyless records at all calls, even in an untaken
    arm. The ordinary call engine checks the capacity constraint each
    time a push is reached. The audit allows no user call, ghost step
    or unverified loop annotation. -/
namespace Makoto.S1.HostReserve.VC.PushAudit
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def supported : HeapOp → Bool
  | .VecNew | .VecTryReserve | .VecPush => true
  | _ => false

def spelling : Schema.Ty → Option String
  | .Bool => some "bool"
  | .Int .U8 => some "u8"
  | .Int .I8 => some "i8"
  | _ => none

def element (g : Func) (op : HeapOp) : Option Schema.Ty := do
  let ty ← if op = .VecNew then some g.ret else g.locals.head?.map (·.ty)
  let .Vec t := ty | none
  return t

def operation (g : Func) : Option HeapOp := do
  let op ← Calls.opOf g
  guard (supported op = true)
  let t ← element g op
  let name ← spelling t
  let r ← Heap.Contracts.record t name op
  let a ← Windows.CoreBytes.encode 256 g.json
  let b ← Windows.CoreBytes.encode 256 r.json
  guard (a = b)
  return op

def target (p : Schema.Program) (f : Func) (i : Nat) :=
  p.fns[i]?.any fun g => (operation g).isSome && g.effects.all fun e => f.effects.contains e

def instructions (p : Schema.Program) (f : Func) : Nat → Block → Bool
  | 0,body => body.isEmpty
  | k+1,body => body.all fun stmt => match stmt.kind with
    | .Call _ (.Fn i) _ [] => target p f i
    | .If _ yes no => instructions p f k yes && instructions p f k no
    | .While head _ [] [] tail _ => instructions p f k head && instructions p f k tail
    | .Let _ _ | .Assign _ _ | .Drop _ | .Break _ | .Continue _ | .Return _ => true
    | _ => false

def policy (p : Schema.Program) (k : Nat) (f : Func) :=
  match f.body with
  | none => (operation f).isSome
  | some body =>
    f.intrinsic.isNone && f.contractCases.isEmpty && f.traitContract.isNone &&
    f.decreases.isEmpty && f.requires.isEmpty && !f.ensures.isEmpty &&
    f.params.all (fun q => decide (q.mode = Schema.ParamMode.Value)) &&
    f.locals.all (fun d => !d.ghost) && Calls.declared p f && instructions p f k body

variable {p : Schema.Program} {f : Func} {k i : Nat} {body : Block}

theorem canonical (ok : target p f i = true) :
    ∃ g op t name r, p.fns[i]? = some g ∧ g.body = none ∧ Calls.opOf g = some op ∧
      supported op = true ∧ Heap.Contracts.record t name op = some r ∧ g.json = r.json ∧
      ∀ e ∈ g.effects, f.effects.contains e = true := by
  simp only [target,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists,
    List.all_eq_true,operation,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨g,idx,⟨_,op,acted,_,supp,t,_,name,_,r,pub,_,one,_,two,_,rfl,rfl⟩,effects⟩ := ok
  exact ⟨g,op,t,name,r,idx,Calls.opBody acted,acted,supp,pub,
    Windows.CoreBytes.encode_injective one two,effects⟩

theorem called {dst : Option Nat} {args : List Schema.Arg} {ghosts : List Schema.Spec}
    {site : Nat} {sp : Schema.Span} (ok : instructions p f k body = true)
    (inside : Stmt.mk (.Call dst (.Fn i) args ghosts) site sp ∈ body) :
    ghosts = [] ∧ target p f i = true := by
  cases k with
  | zero => rw [List.isEmpty_iff.mp ok] at inside; contradiction
  | succ k =>
    have checked := List.all_eq_true.mp ok _ inside
    cases ghosts with
    | cons => contradiction
    | nil => exact ⟨rfl,checked⟩

theorem push {id : Option Nat} {cap : Nat} {xs : List Full.Value} {x : Full.Value}
    {out : Calls.Effect} (ok : Calls.operate .VecPush [.node (.vec id cap) xs,x] = some out) :
    xs.length < cap ∧ out = ([.node (.vec id cap) (xs ++ [x]),empty],[],Full.unit) := by
  rw [Calls.operate] at ok
  split at ok <;> try contradiction
  exact ⟨by assumption,(Option.some.inj ok).symm⟩

#print axioms canonical
#print axioms called
#print axioms push
end Makoto.S1.HostReserve.VC.PushAudit
