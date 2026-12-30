import HostMixedReceiptExpansion

/-! Independent branch reconstruction for one distinct positive
    Euclidean divisor. Preserve each input binder, hypothesis and
    order. The branch calculation supplements the proof of the
    original claim under the decoded specification equations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Expansion
open NativeProof EvidenceReplay

def plus (enabled : Bool) : Term → Term
  | .app 0 (.cons a (.cons b .nil)) => if enabled then
      .bin .mod (.bin .add a b) (.int 256) else .app 0 (.cons a (.cons b .nil))
  | .bin op a b => .bin op (plus enabled a) (plus enabled b)
  | t => t

structure Quotient where
  value : Term
  divisor : Int
  result : Term

def Quotient.times (q : Quotient) : Term := .bin .mul (.int q.divisor) q.result

def Quotient.limits (q : Quotient) : Term :=
  .bin .and (.bin .le q.times q.value)
    (.bin .lt q.value (.bin .add q.times (.int q.divisor)))

def Quotient.replace (q : Quotient) : Term → Term
  | .bin op a b => if a = q.value ∧ b = .int q.divisor ∧ op = .div then q.result
    else if a = q.value ∧ b = .int q.divisor ∧ op = .mod then .bin .sub a q.times
    else .bin op (q.replace a) (q.replace b)
  | t => t

def pair : Term → Option (Term × Int)
  | .bin op a b =>
    match op,b with
    | .div,.int d | .mod,.int d => if d > 0 then some (a,d) else none
    | _,_ => pair a <|> pair b
  | _ => none

def lower (p : Schema.Program) (g : Obligation) : Option Obligation := do
  let claim := plus (WorkspaceModel.recognized p) g.claim
  let (n,d) ← (g.hyps ++ [claim]).findSome? pair
  let i := g.binders.foldl (fun i v => max i (v.id+1)) 0
  let q := Quotient.mk n d (.var (.free i .MathInt))
  return { g with
    binders := g.binders ++ [⟨i,.MathInt,.result⟩],
    hyps := g.hyps.map q.replace ++ [q.limits], claim := q.replace claim }

theorem freshIndex (xs : List Var) (start : Nat) :
    let next := xs.foldl (fun i v => max i (v.id+1)) start
    start ≤ next ∧ ∀ v ∈ xs, v.id < next := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    have step := ih (max start (a.id+1))
    dsimp only [List.foldl_cons] at step ⊢
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) step.1,?_⟩
    intro v m
    rcases List.mem_cons.mp m with rfl | tail
    · exact Nat.le_trans (Nat.le_max_right _ _) step.1
    exact step.2 v tail

#print axioms freshIndex
end Receipts.Expansion
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
