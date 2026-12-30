import HostMixedReceiptEquations

/-! Reconstruct the final payload comparison after literal port
    parsing. Each call supplies an option and two copies. Allocate
    a tag and a payload for each actual binder. An absent result has
    no payload constraint. Preserve the focused order of aliases
    and the two operands of the residual equality. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.PortComparison
open EchoPortLiteral

structure Call where
  index : Nat
  result : Option Int

def readCall (g : Obligation) (t : Term) : Option Call := do
  let (i,xs) ← candidate t
  guard (facts g i xs)
  return ⟨i,EchoPortLiteral.answer xs⟩

def fresh (v : Var) : List Var :=
  [⟨2*v.id,.Bool,v.role⟩,⟨2*v.id+1,.MathInt,v.role⟩]

def tag (i : Nat) (yes : Bool) : Term :=
  .bin .eq (.var (.free (2*i) .Bool)) (.node .Bool (.bool yes) .nil)

def value (i : Nat) : Term := .var (.free (2*i+1) .MathInt)

def Call.tags (c : Call) : List Term :=
  [c.index,c.index+2,c.index+1].map fun i => tag i c.result.isSome

def Call.copies (c : Call) : List Term :=
  [2,1].map fun j =>
    let same := Term.bin .eq (value (c.index+j)) (value c.index)
    if c.result.isSome then same else .bin .imp (tag c.index true) same

def Call.bounds (c : Call) : List Term :=
  match c.result with
  | none => []
  | some n => [.bin .eq (value c.index) (.int n),(value c.index).range .U16]

def Call.fixed (c : Call) : List Term := c.tags ++ c.copies ++ c.bounds

def lower (g : Obligation) : Option Obligation := do
  let calls := g.hyps.filterMap (readCall g)
  let left::right::earlier := calls.reverse | none
  guard (left.result.isSome && right.result.isSome)
  guard (g.binders.map Var.name = calls.flatMap (fun c =>
    [0,1,2].map fun j => .free (c.index+j) resultTy))
  let .bin .and _ last := g.claim | none
  guard (last = alias (left.index+2) (right.index+2))
  let hyps := earlier.reverse.flatMap Call.fixed ++ right.tags ++ right.copies ++
    left.copies ++ left.bounds ++ right.bounds ++ left.tags
  return { g with
    binders := g.binders.flatMap fresh
    hyps := hyps
    claim := .bin .eq (value left.index) (value right.index) }

theorem distinctFields (u v : Var) {x y : Var} (hx : x ∈ fresh u) (hy : y ∈ fresh v)
    (same : x.id = y.id) : u.id = v.id ∧ x.ty = y.ty := by
  simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp only at same ⊢
  all_goals first | omega | exact ⟨by omega,True.intro⟩

#print axioms distinctFields
end Receipts.PortComparison
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
