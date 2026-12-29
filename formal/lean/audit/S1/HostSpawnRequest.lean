import HostSpawnArgs

/-! Build a spawn request from typed decoded operands. Every copied
    scalar has its declared width. Every moved cell has a corresponding
    scheduler grant. No worker id is selected by this check. -/
namespace Makoto.S1.HostSpawn.Decoded
open SharedCells Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000

def cell (x : Value) (ty : Schema.Ty) (h : Handle) :=
  match ty,h.kind,x with
  | .Shared (.Mutex _),.mutex,.shared (.mutex i) => h.id == i
  | .Shared (.Atomic _),.atomic,.shared (.atomic i) => h.id == i
  | _,_,_ => false

def integer (t : Schema.Ty) (x : Value) :=
  match t,x with
  | .Int w,.scalar (.num k n) => decide (k = scalar w ∧ k.Fits n)
  | _,_ => false

def grants (f : Schema.Func) (hs : List Handle) :
    List Schema.Operand → List Value → Option (List Handle)
  | [],[] => some []
  | o::os,x::xs => do
    let t ← tyOf f o
    let rest ← grants f hs os xs
    match o with
    | .Move _ => return (← hs.find? (cell x t))::rest
    | _ => guard (integer t x); return rest
  | _,_ => none

def request (f : Schema.Func) (q : Snapshot) (dst fid : Nat) (args : List Schema.Operand) :
    Option Request := do
  let os ← translateAll args
  let (xs,s) ← S1.operands q.slots os
  let hs ← grants f q.grants.cells args xs
  let a : Request := ⟨dst,fid,s,fun i => xs[i]?,hs⟩
  guard (accepts q a)
  return a

variable {f : Schema.Func} {args : List Schema.Operand} {q : Snapshot} {a : Request}
  {dst fid : Nat} {xs : List Value} {hs copies : List Handle}

inductive Captures (f : Schema.Func) (hs : List Handle) :
    List Schema.Operand → List Value → List Handle → Prop where
  | nil : Captures f hs [] [] []
  | shared {i x t h os xs cs} (ty : tyOf f (.Move i) = some t) (granted : h ∈ hs)
      (matchCell : cell x t h = true) (rest : Captures f hs os xs cs) :
      Captures f hs (.Move i::os) (x::xs) (h::cs)
  | number {o x t os xs cs} (ty : tyOf f o = some t)
      (mode : ∀ i, o ≠ .Move i) (typed : integer t x = true) (rest : Captures f hs os xs cs) :
      Captures f hs (o::os) (x::xs) cs

theorem classified (ok : grants f hs args xs = some copies) : Captures f hs args xs copies := by
  induction args generalizing xs copies with
  | nil =>
    cases xs <;> simp only [grants,Option.some.injEq] at ok
    · subst copies; exact .nil
    · contradiction
  | cons o os ih =>
    cases xs with
    | nil => contradiction
    | cons x rest =>
      rw [grants] at ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨t,ty,cs,tail,head⟩ := ok
      have proved := ih tail
      cases o with
      | Move i =>
        simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at head
        obtain ⟨h,found,rfl⟩ := head
        exact .shared ty (List.mem_of_find?_eq_some found) (List.find?_some found) proved
      | Copy i =>
        simp only [Option.bind_eq_some_iff,Raw.Full.Static.guarded,
          Option.pure_def,Option.some.injEq] at head
        obtain ⟨_,typed,rfl⟩ := head
        exact .number ty (by simp) typed proved
      | Const c =>
        simp only [Option.bind_eq_some_iff,Raw.Full.Static.guarded,
          Option.pure_def,Option.some.injEq] at head
        obtain ⟨_,typed,rfl⟩ := head
        exact .number ty (by simp) typed proved

theorem counts (h : Captures f hs args xs copies) : xs.length = args.length ∧
    copies.length = (args.flatMap operandMoves).length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | shared _ _ _ _ ih => simp [operandMoves,ih.1,ih.2]
  | @number o _ _ _ _ _ _ mode _ _ ih =>
    cases o <;> simp [operandMoves,ih.1,ih.2] at mode ⊢

structure Prepared (f : Schema.Func) (q : Snapshot) (dst fid : Nat)
    (args : List Schema.Operand) (a : Request) : Prop where
  target : a.dst = dst
  workerId : a.tag = fid
  checked : accepts q a = true
  arguments : ∃ os xs, translateAll args = some os ∧
    S1.operands q.slots os = some (xs,a.residual) ∧ (∀ i, a.entry i = xs[i]?) ∧
    Captures f q.grants.cells args xs a.copies

theorem prepared (ok : request f q dst fid args = some a) : Prepared f q dst fid args a := by
  simp only [request,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨os,translated,⟨xs,t⟩,read,cs,got,_,checked,rfl⟩ := ok
  exact ⟨rfl,rfl,checked,os,xs,translated,read,fun _ => rfl,classified got⟩

end Makoto.S1.HostSpawn.Decoded
