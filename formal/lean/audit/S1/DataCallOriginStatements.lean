import DataCallLocalBytes

/-! A pre-order listing of the statements of one function, including
    all conditional arms, switch arms, loop headers and loop bodies.
    Calling a different function never imports its statements. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Origin
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

mutual
  def statements : Block → List Stmt
    | [] => []
    | (x@⟨k, _, _⟩) :: rest => x :: (nested k ++ statements rest)

  def nested : StmtKind → List Stmt
    | .If _ yes no => statements yes ++ statements no
    | .Switch _ arms => alternatives arms
    | .While head _ _ _ body _ => statements head ++ statements body
    | _ => []

  def alternatives : List SwitchArm → List Stmt
    | [] => []
    | ⟨_, body⟩ :: rest => statements body ++ alternatives rest
end

theorem append (left right : Block) :
    statements (left ++ right) = statements left ++ statements right := by
  induction left with
  | nil => simp [statements]
  | cons x xs ih => cases x; simp only [List.cons_append,statements,ih,List.append_assoc]

#print axioms append
end Makoto.S1.Raw.Full.Calls.Separation.Origin
