import DataGhostSound

/-! Kernel controls for the snapshot shapes used by ledger and Norito. -/
namespace Makoto.S1.Raw.Full.Goal.Ghost.Cases
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def span : Span := ⟨0,0,0⟩
private def slice (k : IntTy) : Ty := .Slice (.Int k)
private def src (k : IntTy) : LocalDecl := ⟨.Source "buf" 0,slice k,false,false,span⟩
private def dst (k : IntTy) : LocalDecl := ⟨.Source "before" 0,.Seq (.Int k),true,false,span⟩
private def read (k : IntTy) : Spec := ⟨.View ⟨.Local 0,slice k,span⟩,.Seq (.Int k),span⟩
private def snapshot (k : IntTy) : StmtKind := .Ghost (.Let 1 (read k))
private def fn (k : IntTy) : Func :=
  ⟨⟨"test","snapshot"⟩,false,false,false,false,[],[⟨0,.RefMut⟩],.Unit,[src k,dst k],
    [],[],none,[],[],some [⟨snapshot k,0,span⟩,⟨.Return none,1,span⟩],none,false,span⟩
private def p : Program := ⟨"snap",["proof.mkt"],[],[],[],[],[fn .U64],[],some 0⟩
private def current (k : IntTy) : Term := .var (.free 0 (slice k))
private def cur (k : IntTy) : List (Option Term) := [some (current k),none]
private def saved (k : IntTy) : Var := ⟨1,slice k,.version 1 0⟩

/-- The current pointer stays put. Only the specification sees the copy. -/
theorem snapshots :
    (bind p (fn .U64) 1 [1,0] (cur .U64) 1 (read .U64)).map Prod.fst = some (saved .U64) ∧
    (bind p (fn .U8) 1 [1,0] (cur .U8) 1 (read .U8)).map Prod.fst = some (saved .U8) ∧
    locals (fn .U64) [saved .U64] (cur .U64) = [some (current .U64),some (.var (saved .U64).name)] ∧
    locals (fn .U8) [] (cur .U8) = cur .U8 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- An absent or ill-typed proof name cannot turn a value in a runtime
    coordinate into a specification binding. -/
theorem missing :
    locals (fn .U8) [saved .U64] (cur .U8) = cur .U8 ∧
    locals (fn .U8) [{saved .U8 with role := .version 1 1}] (cur .U8) = cur .U8 ∧
    locals (fn .U8) [saved .U8] [some (current .U8),some (current .U8)] = cur .U8 ∧
    locals {fn .U8 with locals := [src .U8,{dst .U8 with ty := .Int .U8}]}
      [saved .U8] [some (current .U8),some (current .U8)] = cur .U8 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- An executable destination, a different element type, an unreadable
    source and a double definition all fail. -/
theorem refuse :
    bind p (fn .U64) 1 [0,0] [none,none] 0 (read .U64) = none ∧
    bind p (fn .U64) 1 [1,0] (cur .U64) 1 (read .U8) = none ∧
    bind p (fn .U64) 1 [1,0] [none,none] 1 (read .U64) = none ∧
    bind p (fn .U64) 1 [1,1] (cur .U64) 1 (read .U64) = none ∧
    bind p {fn .U64 with locals := [src .U64,{dst .U64 with ghost := false}]}
      1 [1,0] (cur .U64) 1 (read .U64) = none ∧
    bind p {fn .U64 with locals := [src .U64,{dst .U64 with isMutable := true}]}
      1 [1,0] (cur .U64) 1 (read .U64) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The static state never authorizes a move or copy from the erased slot.
    A declaration in the argument list and a scalar ghost both fail. -/
theorem erased :
    Static.atomic p (fn .U64) (Static.begin (fn .U64)) (snapshot .U64) = some (Static.begin (fn .U64)) ∧
    Static.operand p (fn .U64) (Static.begin (fn .U64)) (.Move 1) = none ∧
    Static.operand p (fn .U64) (Static.begin (fn .U64)) (.Copy 1) = none ∧
    Static.atomic p (fn .U64) (Static.begin (fn .U64)) (.Ghost (.Let 0 (read .U64))) = none ∧
    slotKinds 1 [src .U64,dst .U64] = true ∧ slotKinds 2 [src .U64,dst .U64] = false ∧
    slotKinds 1 [src .U64,{dst .U64 with ty := .Int .U64}] = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def truth (b : Bool) : Spec := ⟨.Bool b,.Bool,span⟩
private def checkFalse : GhostStmt := ⟨.Assert (truth false) .Auto,7,span⟩
private def branch (b : Bool) (xs ys : List GhostStmt) : StmtKind := .Ghost (.If (truth b) xs ys)
private def make (b : Bool) (xs ys : List GhostStmt) :=
  simple p (fn .U8) [] 6 0 [] ⟨[],[],[]⟩ (branch b xs ys)
private def obligation (b : Bool) : Obligation :=
  ⟨some 7,.assertion,[],[.prop b],.prop false⟩

/-- The then arm is checked at its own site under the guard. Only the
    implication survives the join, even when the guard is false. -/
theorem guarded (b : Bool) :
    (make b [checkFalse] []).map Out.goals = some [obligation b] ∧
    ((make b [checkFalse] []).bind Out.next).map Sym.facts =
      some [.bin .or (.prop b) (.not (.prop b)),.bin .imp (.prop b) (.prop false)] := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem reachable [Meaning] : (obligation false).Valid p ∧ ¬(obligation true).Valid p := by
  constructor
  · intro ρ _ hs
    exact hs _ (.head _)
  · intro ok
    have wrong := ok (fun _ => .unit) (by simp [obligation]) (by simp [obligation])
    simp [obligation] at wrong

theorem refuseBranches :
    make false [] [] = none ∧ make false [checkFalse] [checkFalse] = none ∧
    make true [checkFalse,checkFalse] [] = none ∧
    make true [⟨.Assume (truth false),7,span⟩] [] = none ∧
    Static.atomic p (fn .U8) (Static.begin (fn .U8)) (branch true [checkFalse] [checkFalse]) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms guarded
#print axioms reachable
#print axioms refuseBranches

#print axioms snapshots
#print axioms missing
#print axioms refuse
#print axioms erased
end Makoto.S1.Raw.Full.Goal.Ghost.Cases
