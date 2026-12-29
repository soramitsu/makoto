import DataCallGuardHistory
import DataCallGuardRunBounds

/-! Use the swap call's normal row generator. The old hypotheses
    cannot close either changed index. A later branch can supply a
    new fact without losing an unrelated comparison. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Facts
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 46000000
set_option maxRecDepth 65536

variable {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {m : Store} {b : Budget} {f g : Func} {c z : Config Window}
    {pairs : List (Nat × Nat)} {yes no : Block} {positive : Bool}

open Swap.Exec (P F)

def approved (xs : List (Nat × Nat)) : Bool :=
  match emit P 1 (facts (select F xs)) Swap.call with
  | some [row] => row.rows.length == 1 && (Scan.questions row).all proves
  | _ => false

def active := [(1,2),(3,4),(1,4),(3,2)]
def updated (l : Nat) := prune (touched (.Assign ⟨l,[]⟩ (.Copy 1))) active

theorem overwrite :
    approved active = true ∧ updated 3 = [(1,2),(1,4)] ∧ updated 4 = [(1,2),(3,2)] ∧
    approved (updated 3) = false ∧ approved (updated 4) = false ∧
    approved (prune [1] active) = true ∧ approved (prune [2] active) = true := by
  all_goals decide

theorem retested (positive : Bool) :
    approved (learn (updated 3) 3 4 6 positive positive) = true ∧
    approved (learn (updated 4) 3 4 6 positive positive) = true ∧
    approved (learn (updated 3) 3 4 6 positive (!positive)) = false ∧
    approved (learn (updated 4) 3 4 6 positive (!positive)) = false := by
  cases positive
  all_goals decide

theorem edits :
    approved (prune (touched (.Call (some 3) (.Fn 0) [] [])) active) = false ∧
    approved (prune (touched (.Call none (.Fn 0) [.Mut ⟨4,[]⟩] [])) active) = false ∧
    approved (prune (touched (.Let 2 (.Use (.Move 3)))) active) = false ∧
    approved (prune (touched Swap.call.kind) active) = true ∧
    select F [(3,4),(3,5),(3,7),(0,4),(1,2)] = [(3,4),(1,2)] := by
  all_goals decide

#print axioms overwrite
#print axioms retested
#print axioms edits
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Facts
