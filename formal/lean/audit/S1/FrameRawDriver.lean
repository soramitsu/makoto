import FrameRawStep
import FrameRawValue

/-! Use ordinary source values, retaining the slot-model operations on
    copies and destinations. All non-expression transitions are shared
    with the storage driver. Both rejection and a successful successor
    agree whenever the active machine has a well-typed stack. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

open Storage

def rvalue (s : Locals) : TExpr → Option (Live × Locals)
  | .use o => operand s o
  | e => do
    let v ← value (view s) e
    return (⟨.val,v⟩,s)

def statement (p : Program) (n : Nat) (s : Locals) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Activation) : TStmt → Option Machine
  | .letv d e => do
    let (x,source) ← rvalue s e
    let t ← store source d x
    return .active n (⟨t,k,l⟩ :: rest)
  | a => Storage.statement p n s k l rest a

def next (p : Program) : Machine → Option Machine
  | .active n (⟨s,.block stmts pc :: k,l⟩ :: rest) => do
    if pc = stmts.length then return .active n (⟨s,k,l⟩ :: rest)
    let a ← stmts[pc]?
    let m ← RuntimeEntry.step n maxSteps
    statement p m s (.block stmts (pc+1) :: k) l rest a
  | x => Storage.next p x

variable {fs : Signatures} {p : Program} {f : TypedFn} {s : Locals} {e : TExpr}
    {t : Ty} {x y : Machine}

theorem expression (typed : Typed f.locals (view s)) (inf : e.infer f.locals = some t) :
    rvalue s e = Storage.rvalue s e := by
  have same := projection typed inf
  cases e with
  | use => rfl
  | _ => simp [rvalue,Storage.rvalue,← same]

theorem dispatched (p : Program) (n : Nat) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Activation) {a : TStmt}
    (typed : Typed f.locals (view s)) (decl : checkStmt f.locals f.signature fs a = true) :
    statement p n s k l rest a = Storage.statement p n s k l rest a := by
  cases a with
  | letv d e =>
    simp only [checkStmt,Bool.and_eq_true] at decl
    obtain ⟨_,_,inf⟩ := same decl.2
    simp [statement,Storage.statement,expression typed inf]
  | _ => rfl

theorem step (p : Program) (safe : Safe fs x.project) :
    next p x = Storage.next p x := by
  cases x with
  | returned => rfl
  | active n frames =>
    cases frames with
    | nil => rfl
    | cons top rest =>
      rcases top with ⟨s,k,l⟩
      cases k with
      | nil => rfl
      | cons c k =>
        cases c with
        | loop => rfl
        | block stmts pc =>
          obtain ⟨f,_,typed,ready,_⟩ := safe
          by_cases atEnd : pc = stmts.length
          · simp [next,Storage.next,atEnd]
          cases get : stmts[pc]? with
          | none => simp [next,Storage.next,atEnd,get]
          | some a =>
            obtain ⟨decl,_⟩ := nextStmt ready get
            cases paid : RuntimeEntry.step n maxSteps with
            | none => simp [next,Storage.next,atEnd,get,paid]
            | some m =>
              simp [next,Storage.next,atEnd,get,paid]
              exact dispatched _ _ _ _ _ typed decl

theorem move (checked : Checked p fs) (safe : Safe fs x.project)
    (hit : next p x = some y) :
    Storage.next p x = some y ∧ Safe fs y.project := by
  rw [step p safe] at hit
  exact ⟨hit,preserved checked safe (Storage.advance hit)⟩

end NativeProof.Frames.Raw
