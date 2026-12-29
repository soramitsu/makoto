import SharedHeapMove
import EchoSharedCore
import HeapBridge

/-! Decode whole-root Shared operations from the existing Core grammar.
    The checker compares both intrinsic records to Heap.Contracts.record,
    including their contracts. Its typed input guard uses Full.fits on
    ownership-bearing payloads. -/
namespace Makoto.S1.Raw.Full.SharedHeap
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Interface where
  ty : Schema.Ty
  spelling : String

def typedAt (f : Func) (i : Nat) (ty : Schema.Ty) : Bool :=
  (f.locals[i]?).any fun d => !d.ghost && decide (d.ty = ty)

def linkedOp (p : Schema.Program) (a : Interface) (i : Nat) (op : HeapOp) : Bool :=
  EchoShared.matchesRecord p i a.ty a.spelling op

def effect (p : Schema.Program) (f : Func) (a : Interface) (oracle : Heap.Oracle)
    (s : State) : StmtKind → Option State
  | .Call (some dst) (.Fn fn) [.Value o] [] => do
    guard (linkedOp p a fn .SharedTryNew && f.effects.contains .Alloc &&
      typedAt f dst (.Option (.Shared a.ty)))
    let (v,_) ← readOperand s.data.store o
    guard (fits p false 64 a.ty v)
    allocate oracle s dst o
  | .Call (some dst) (.Fn fn) [.Shared ⟨src,[]⟩] [] => do
    guard (linkedOp p a fn .SharedClone && typedAt f src (.Shared a.ty) &&
      typedAt f dst (.Shared a.ty))
    let (.active _ _ c,_) ← pick src s.cells | none
    guard (fits p false 64 a.ty c.value)
    alias oracle s src dst
  | .Let dst (.Use (.Move src)) => do
    guard (typedAt f src (.Shared a.ty) && typedAt f dst (.Shared a.ty))
    move s src dst
  | .Drop ⟨src,[]⟩ => do
    guard (typedAt f src (.Shared a.ty) || typedAt f src (.Option (.Shared a.ty)))
    drop s src
  | _ => none

def choose (f : Func) (a : Interface) (s : State) : StmtKind → Option (State × Raw.Block)
  | .Switch (.Move src) [⟨.Bind 1 [some dst],yes⟩,⟨.None,no⟩] => do
    guard (typedAt f src (.Option (.Shared a.ty)) && typedAt f dst (.Shared a.ty))
    let (.pending _ answer,_) ← pick src s.cells | none
    match answer with
    | none => return (← drop s src,no)
    | some _ => return (← expose s src dst,yes)
  | _ => none

def sequence (p : Schema.Program) (f : Func) (a : Interface) (oracle : Heap.Oracle)
    (s : State) : Raw.Block → Option State
  | [] => some s
  | x::xs => do
    let t ← effect p f a oracle s x.kind
    sequence p f a oracle t xs

variable {p : Schema.Program} {f : Func} {a : Interface} {oracle : Heap.Oracle}
    {s t : State} {k : StmtKind} {code : Raw.Block}

theorem effectKept (valid : Good s) (ok : effect p f a oracle s k = some t) : Kept s t := by
  unfold effect at ok
  split at ok <;> try contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨_,_,_,_,_,_,_,op⟩ := ok
    exact (keptAlloc valid op).1
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨_,_,e,_,_,ok⟩ := ok
    cases e <;> try contradiction
    simp only [Option.bind_eq_some_iff] at ok
    exact keptAlias valid ok.choose_spec.2
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    exact keptMove valid ok.choose_spec.2
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    exact keptDrop valid ok.choose_spec.2

theorem chooseKept (valid : Good s) (ok : choose f a s k = some (t,code)) : Kept s t := by
  unfold choose at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,e,_,_,ok⟩ := ok
  cases e with
  | active => contradiction
  | pending _ opt =>
    cases opt <;> simp only [Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    · obtain ⟨_,step,rfl,_⟩ := ok
      exact keptDrop valid step
    · obtain ⟨_,step,rfl,_⟩ := ok
      exact keptOpen valid step

theorem sequenceKept (valid : Good s) (ok : sequence p f a oracle s code = some t) :
    Kept s t := by
  induction code generalizing s with
  | nil => cases ok; exact ⟨valid,.refl _⟩
  | cons x xs ih =>
    simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,first,rest⟩ := ok
    have front := effectKept valid first
    exact front.trans (ih front.1 rest)

/-- Bind each observed oracle reply to the complete canonical Core
    record and discharge any proved HeapBridge continuation. -/
theorem contract {i n next : Nat} {op : Heap.Call Full.Value} {r : Heap.Reply Full.Value}
    (linked : linkedOp p a i (Heap.Contracts.tag op) = true)
    (pre : Heap.Pre op) (actual : Heap.run oracle n op = some (r,next)) :
    ∃ raw decl, p.fns[i]? = some raw ∧
      Heap.Contracts.record a.ty a.spelling (Heap.Contracts.tag op) = some decl ∧
      raw.json = decl.json ∧ Heap.Contracts.Ensures decl op r ∧
      next = n + Heap.draws op ∧
      ∀ Q, Heap.Contracts.Obligation decl op Q → Q r := by
  obtain ⟨raw,decl,index,record,same⟩ := EchoShared.sameRecord linked
  obtain ⟨_,_,ran,post,count⟩ := Heap.run_spec pre oracle n
  rw [actual] at ran
  cases ran
  refine ⟨raw,decl,index,record,same,(Heap.Contracts.ensures_iff record pre).mpr post,count,?_⟩
  intro Q proof
  exact ((Heap.Contracts.obligation_iff record Q).mp proof).2.2 r post

end Makoto.S1.Raw.Full.SharedHeap
