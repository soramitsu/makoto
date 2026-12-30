import HostProjectedGoalControl
import HostProjectedLengthAll

/-! Read the row named by a length comparison. Every index must
    name a parameter. The sequence may be nested to arbitrary depth.
    Carry the element types to interpret even an out-of-domain read. -/
namespace Makoto.S1.HostReserve.Projected.Rows
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env : Lengths.Origin}
abbrev Steps := List (Nat × Schema.Ty)

def walk (p : Schema.Program) (cur : Nat → Goal.Image) :
    Steps → Goal.Image → Goal.Image
  | [],u => u
  | (i,ty)::xs,u =>
    walk p cur xs (Goal.nth (Goal.default p ty) u.children (cur i).num)

def chain : Spec → Option (Nat × Steps)
  | ⟨.Local i,_,_⟩ => some (i,[])
  | ⟨.View e,.Seq _,_⟩ => chain e
  | ⟨.SeqIndex e ix,ty,_⟩ => do
    let (base,xs) ← chain e
    let i ← Ranges.narrow ix
    return (base,xs ++ [(i,ty)])
  | _ => none

def parse : Spec → Option (Nat × Nat × Steps)
  | ⟨.Binary .Lt lhs ⟨.SeqLen e,.MathInt,_⟩,.Bool,_⟩ => do
    let j ← Ranges.narrow lhs
    let (i,xs) ← chain e
    return (j,i,xs)
  | _ => none

variable {cur : Nat → Goal.Image} {xs ys : Steps}

theorem appended (u : Goal.Image) :
    walk p cur (xs ++ ys) u = walk p cur ys (walk p cur xs u) := by
  induction xs generalizing u with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨i,ty⟩ := a
    rw [List.cons_append,walk,walk,ih]

variable [Goal.Meaning] {view : Goal.View} {b : Spec}

theorem path (ok : chain b = some (i,xs)) :
    Goal.mean p view b = walk p view.cur xs (view.cur i) := by
  fun_induction chain b generalizing i xs
  case case1 => cases ok; rfl
  case case2 ih => exact ih ok
  case case3 ih =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,prior,_,num,rfl,rfl⟩ := ok
    rw [Goal.mean,ih prior,Ranges.scalar num,appended]
    rfl
  case case4 => contradiction

theorem denotes (ok : parse b = some (j,i,xs)) :
    (Goal.mean p view b).yes ↔ (view.cur j).num <
      ((walk p view.cur xs (view.cur i)).children.length : Int) := by
  unfold parse at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,num,_,_,prior,rfl,rfl,rfl⟩ := ok
  simp only [Goal.mean,Ranges.scalar num,path prior,Goal.meanBinary,Goal.judgedYes]
  rfl

#print axioms appended
#print axioms path
#print axioms denotes
end Makoto.S1.HostReserve.Projected.Rows
