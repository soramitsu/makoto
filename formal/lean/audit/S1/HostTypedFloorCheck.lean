import HostTypedForkTransfer

/-! Check that the activation holding a scheduler handle stays on the stack
    while ordinary code runs. Match the data stack to the control stack at
    every cut, including cuts inside nested calls. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

namespace Floor

private def operand : Schema.Operand → List Nat
  | .Copy i | .Move i => [i]
  | .Const _ => []

private def atPlace (q : Schema.Place) := q.localId :: q.proj.flatMap fun
  | .Index i => [i]
  | .Range i j => [i,j]
  | _ => []

private def inputs : Schema.Rvalue → List Nat
  | .Use o | .Coerce o | .Unary _ o | .Cast o _ _ | .Repeat o _ | .Some o | .Unbox o
  | .Unpack o => operand o
  | .Binary _ a b => operand a ++ operand b
  | .Struct _ os | .Array os | .Variant _ _ os => os.flatMap operand
  | .Load q | .Len q | .Tag q => atPlace q
  | .None => []

private def argument : Arg → List Nat
  | .Value o => operand o
  | .Mut q | .Shared q => atPlace q
  | .Scratch _ | .Const _ => []

def reads : StmtKind → List Nat
  | .Let _ rv => inputs rv
  | .Assign q o => atPlace q ++ operand o
  | .Drop q | .VariantCheck q _ => atPlace q
  | .BoundsCheck _ o q => operand o ++ atPlace q
  | .RangeCheck q lo hi _ _ => atPlace q ++ operand lo ++ operand hi
  | .If c _ _ | .Switch c _ | .While _ c _ _ _ _ => operand c
  | .Return (some o) => operand o
  | .Call _ _ args _ => args.flatMap argument
  | .Spawn d _ args => d :: args.flatMap operand
  | .WithLock dst q _ args => dst.toList ++ atPlace q ++ args.flatMap argument
  | .Return none | .Unreachable | .Ghost _ | .Break _ | .Continue _ => []

/-- Exclude writes and executable operands in the holder. A nested function
    may freely use the same local number in its own activation. -/
def clear {C : Type} (cur : Raw.Cursor C) (slot : Nat) : Raw.Spine C → Bool
  | .block c :: _ => match cur.fetch c with
    | some (stmt,_) => decide (slot ∉ Calls.touched stmt.kind ∧ slot ∉ reads stmt.kind)
    | none => true
  | .loop l .head _ :: _ => decide (slot ∉ operand l.cond)
  | _ => true

private abbrev snapshot (a : Calls.Act) : Nat × List Nat × Calls.Targets × Option Nat ×
    List Raw.Full.Value × List Nat × List Raw.Full.Ticket :=
  (a.fid,a.views,a.back,a.dst,a.store.locals,a.store.retired,a.store.tickets)

private theorem unique {a w : Calls.Act} (h : snapshot a = snapshot w) : a = w := by
  rcases a with ⟨_,⟨_,_,_⟩,_,_,_⟩
  rcases w with ⟨_,⟨_,_,_⟩,_,_,_⟩
  simp only [snapshot,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

set_option synthInstance.maxSize 1024 in
private local instance : DecidableEq Calls.Act := fun a w =>
  decidable_of_iff (snapshot a = snapshot w) ⟨unique,congrArg snapshot⟩

def pinned {C : Type} (start : Calls.State) (slot : Nat)
    (c : Raw.Config C) (s : Calls.State) : Bool :=
  decide (start.saved.length ≤ s.saved.length ∧ c.live.fid = s.live.fid ∧
    c.saved.map (·.fid) = s.saved.map (·.fid) ∧
    s.room + s.saved.length = start.room + start.saved.length) &&
  match s.acts.drop (s.saved.length - start.saved.length) with
  | [] => false
  | a :: tail => decide (tail = start.saved ∧ a.fid = start.live.fid ∧
      a.views = start.live.views ∧ a.back = start.live.back ∧ a.dst = start.live.dst ∧
      a.store.locals[slot]? = some Raw.Full.empty)

structure Pinned {C : Type} (start : Calls.State) (slot : Nat)
    (c : Raw.Config C) (s : Calls.State) : Prop where
  floor : start.saved.length ≤ s.saved.length
  live : c.live.fid = s.live.fid
  saved : c.saved.map (·.fid) = s.saved.map (·.fid)
  room : s.room + s.saved.length = start.room + start.saved.length
  holder : ∃ a, s.acts.drop (s.saved.length - start.saved.length) = a :: start.saved ∧
    a.fid = start.live.fid ∧ a.views = start.live.views ∧ a.back = start.live.back ∧
    a.dst = start.live.dst ∧ a.store.locals[slot]? = some Raw.Full.empty

theorem held {C : Type} {start s : Calls.State} {slot : Nat} {c : Raw.Config C}
    (ok : pinned start slot c s = true) : Pinned start slot c s := by
  simp only [pinned,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨depth,live,saved,room⟩,ok⟩ := ok
  refine ⟨depth,live,saved,room,?_⟩
  split at ok
  · contradiction
  · rename_i a tail eq
    obtain ⟨rfl,rest⟩ := of_decide_eq_true ok
    exact ⟨a,eq,rest⟩

#print axioms held
end Floor
end Makoto.S1.Cooperative.Network.Typed.Fork
