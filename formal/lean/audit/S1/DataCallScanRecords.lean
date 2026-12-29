import DataCallScanBytes

/-! Executable comparison of the parameter and requires lists in the
    published heap declarations. Only the syntax of those four
    preconditions is admitted. Compare span, type and origin as well
    as the operation and arguments at each position. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Scan

private def sameSpan (a b : Span) := a.file == b.file && a.lo == b.lo && a.hi == b.hi

private theorem spanEq {s t : Span} (ok : sameSpan s t = true) : s = t := by
  cases s; cases t
  simpa only [sameSpan,Bool.and_eq_true,beq_iff_eq,Span.mk.injEq,and_assoc] using ok

def sameSpec : Nat → Spec → Spec → Bool
  | 0,_,_ => false
  | n+1,x,y => sameSpan x.span y.span && decide (x.ty = y.ty) &&
    match x.kind,y.kind with
    | .Local i,.Local j => i == j
    | .Lift a,.Lift b | .SeqLen a,.SeqLen b | .View a,.View b | .Capacity a,.Capacity b =>
      sameSpec n a b
    | .Binary op a b,.Binary op' c d =>
      decide (op = op') && sameSpec n a c && sameSpec n b d
    | _,_ => false

theorem specEq {n : Nat} {x y : Spec} (ok : sameSpec n x y = true) : x = y := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨k,t,s⟩ := x
    obtain ⟨l,u,r⟩ := y
    simp only [sameSpec,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨sp,rfl⟩,op⟩ := ok
    cases spanEq sp
    congr 1
    split at op <;> try contradiction
    · exact congrArg _ (beq_iff_eq.mp op)
    · exact congrArg _ (ih op)
    · exact congrArg _ (ih op)
    · exact congrArg _ (ih op)
    · exact congrArg _ (ih op)
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at op
      rw [SpecKind.Binary.injEq]
      exact ⟨op.1.1,ih op.1.2,ih op.2⟩

private def param (a b : Param) := a.localId == b.localId && decide (a.mode = b.mode)

private theorem paramEq {x y : Param} (ok : param x y = true) : x = y := by
  cases x; cases y
  simpa only [param,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Param.mk.injEq] using ok

/-- The deepest required path is comparison, sum, length, view, local. -/
private def clause (a b : Clause) :=
  sameSpan a.span b.span && decide (a.origin = b.origin) && sameSpec 5 a.prop b.prop

private theorem clauseEq {x y : Clause} (ok : clause x y = true) : x = y := by
  cases x; cases y
  simp only [clause,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [Clause.mk.injEq]
  exact ⟨specEq ok.2,ok.1.2,spanEq ok.1.1⟩

private def compareList {α : Type} (matchesAt : α → α → Bool) : List α → List α → Bool
  | [],[] => true
  | x::xs,y::ys => matchesAt x y && compareList matchesAt xs ys
  | _,_ => false

private theorem listEq {α : Type} {f : α → α → Bool}
    (sound : ∀ {x y}, f x y = true → x = y)
    {xs ys : List α} (ok : compareList f xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [compareList,Bool.and_eq_true] at ok
      rw [sound ok.1,ih ok.2]

def recorded (g : Func) (op : HeapOp) : Bool :=
  match Calls.subject op g with
  | none => false
  | some ty =>
    (Heap.Contracts.record ty "" op).any fun row =>
      compareList param row.params g.params && compareList clause row.requires g.requires

def records (p : Program) : Bool :=
  p.fns.all fun g => (opOf g).all fun op => !demands op || recorded g op

theorem declared {p : Program} (ok : records p = true) : declarations p := by
  intro i g op idx tag demand
  have seen := List.all_eq_true.mp ok g (List.mem_of_getElem? idx)
  simp only [tag,Option.all_some,demand,Bool.not_true,Bool.false_or] at seen
  unfold recorded at seen
  split at seen <;> try contradiction
  obtain ⟨row,found,h⟩ := (Option.any_eq_true ..).mp seen
  obtain ⟨params,requires⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨_,"",row,found,listEq paramEq params,listEq clauseEq requires⟩

#print axioms specEq
#print axioms declared
end Scan
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
