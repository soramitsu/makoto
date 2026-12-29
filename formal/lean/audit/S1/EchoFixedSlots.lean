import HostWriteSet
import DataStaticType

/-! Account for an activation's fixed external handles. The side table is
    independent of the ordinary Full.Store. A read of one of these handles
    is confined to the designated lock and atomic operands. The checker
    permits no replacement, transfer, or early exit with a live handle.
    This is a footprint check, separate from validating callee signatures
    or implementing their scheduler effects. -/
namespace Makoto.S1.HostLive.FixedSlots
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Supports {α : Type} (live : List Nat) (s : Nat → Option α) : Prop :=
  ∀ i, (s i).isSome = true ↔ i ∈ live

def external : Schema.Ty → Bool
  | .Shared (.Mutex _) | .Shared (.Atomic (.Int .U64)) => true
  | _ => false

def roots (f : Func) : List Nat :=
  f.locals.zipIdx.filterMap fun (d,i) => if external d.ty then some i else none

def layout (p : Schema.Program) (f : Func) : Bool :=
  f.effects.contains .Thread && Static.bounded p 64 f.ret &&
  f.locals.zipIdx.all fun (d,i) =>
    if external d.ty then !d.ghost && !d.isMutable && (f.params[i]?).any fun a =>
      a.localId == i && a.mode == .Value
    else Static.boundSlot p d

def operand : Schema.Operand → List Nat
  | .Copy i | .Move i => [i]
  | .Const _ => []

def place (q : Schema.Place) : List Nat :=
  q.localId :: (q.proj.flatMap fun
    | .Index i => [i]
    | .Range i j => [i,j]
    | _ => [])

def argument : Arg → List Nat
  | .Value o => operand o
  | .Shared q | .Mut q => place q
  | .Const _ | .Scratch _ => []

def rhs : Rvalue → List Nat
  | .Use o | .Coerce o | .Unary _ o | .Cast o _ _ | .Repeat o _ | .Some o
  | .Unbox o | .Unpack o => operand o
  | .Binary _ x y => operand x ++ operand y
  | .Struct _ xs | .Variant _ _ xs | .Array xs => xs.flatMap operand
  | .Load q | .Len q | .Tag q => place q
  | .None => []

def away (f : Func) (xs : List Nat) : Bool :=
  xs.all fun i => !(roots f).contains i

def atomicRead (p : Schema.Program) (f : Func) (i : Nat) : List Arg → Bool
  | .Shared ⟨j,[.Deref]⟩ :: tail =>
    ((f.locals[j]?).any fun d => decide (d.ty = .Shared (.Atomic (.Int .U64)))) &&
    (p.fns[i]?).any fun g => g.body.isNone && match g.intrinsic,tail with
      | some (.Sync .AtomicLoad),[] => true
      | some (.Sync .AtomicFetchAddWrap),[.Value o] => away f (operand o)
      | _,_ => false
  | _ => false

/-- The ordinary write set omits shared operands, copies, array indices
    and the operands of WithLock. Check the complete runtime footprint. -/
def reads (p : Schema.Program) (f : Func) : StmtKind → Bool
  | .Let _ r => away f (rhs r)
  | .BoundsCheck _ o q | .Assign q o => away f (place q ++ operand o)
  | .RangeCheck q a b _ _ => away f (place q ++ operand a ++ operand b)
  | .VariantCheck q _ | .Drop q => away f (place q)
  | .If o _ _ | .While _ o _ _ _ _ => away f (operand o)
  | .Call _ (.Fn i) args [] => away f (args.flatMap argument) || atomicRead p f i args
  | .WithLock none ⟨j,[.Deref]⟩ _ args =>
    ((f.locals[j]?).any fun d => match d.ty with | .Shared (.Mutex _) => true | _ => false) &&
    away f (args.flatMap argument)
  | .Break _ | .Continue _ => true
  | _ => false

mutual
def stable (p : Schema.Program) (f : Func) (k : StmtKind) : Bool :=
  away f (Calls.touched k) && reads p f k && match k with
    | .If _ yes no => region p f yes && region p f no
    | .While head _ _ _ body _ => region p f head && region p f body
    | _ => true
def region (p : Schema.Program) (f : Func) : Block → Bool
  | [] => true
  | ⟨k,_,_⟩::xs => stable p f k && region p f xs
end

def dropping (f : Func) : StmtKind → Option Nat
  | .Drop ⟨i,[]⟩ => if (roots f).contains i then some i else none
  | _ => none

def erase (live : List Nat) (i : Nat) := live.filter (· != i)

/-- After the first protected drop only the remaining drops and the
    final return are permitted. No nested branch bypasses cleanup. -/
def closes (p : Schema.Program) (f : Func) : List Nat → Block → Bool
  | _,[] => false
  | live,x::xs =>
    match dropping f x.kind with
    | some i => live.contains i && closes p f (erase live i) xs
    | none =>
      match x.kind with
      | .Return value => live.isEmpty && xs.isEmpty && away f (value.toList.flatMap operand)
      | _ => decide (live = roots f) && stable p f x.kind && closes p f live xs

def check (p : Schema.Program) (f : Func) : Bool :=
  layout p f && f.body.any (closes p f (roots f))

variable {p : Schema.Program} {f : Func} {s t : Store} {i : Nat} {k : StmtKind}

theorem outside (ok : stable p f k = true) (slot : i ∈ roots f) : i ∉ Calls.touched k := by
  rw [stable.eq_def] at ok
  have sep := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  intro mem
  have no := List.all_eq_true.mp sep i mem
  simp [slot] at no

theorem localSame {d : Full.Change} (ok : stable p f k = true)
    (ran : Calls.inside f s k = .ok d) (slot : i ∈ roots f) : Calls.Same i s d.data :=
  Calls.insideSame (outside ok slot) ran

theorem hostSame {obs : Host.Observe Inputs} {r : Host.Reply} {w u : Effects.World}
    (ok : stable p f k = true) (ran : HostLive.step p f k obs s w r = some (t,u))
    (slot : i ∈ roots f) : Calls.Same i s t :=
  (outsideCall (outside ok slot) ran).1

theorem retained (ok : stable p f k = true) : dropping f k = none := by
  cases k <;> try rfl
  case Drop q =>
    cases q with
    | mk j proj =>
      cases proj <;> try rfl
      have clear : j ∉ roots f := fun mem => outside ok mem (by simp [Calls.touched])
      simp [dropping,clear]

#print axioms localSame
#print axioms hostSame
#print axioms retained
end Makoto.S1.HostLive.FixedSlots
