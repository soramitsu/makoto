import audit.NativeProof.CoreChunks

/-! Distinguish complete decoded tables by observing one typed instruction.
Every projection here is a pure function. A mismatch proves inequality of
the original tables even if type erasure conceals the changed operand. -/
namespace NativeProof.CoreMatch
open CoreExec TypeErasure

inductive Arm where | head | body | yes | no
inductive Feature where | wordConstant | addition

def instruction : List (Nat × Arm) → Nat → List TStmt → Option TStmt
  | [], index, body => body[index]?
  | (i,arm)::path, index, body => do
    let st ← body[i]?
    let child ← match arm,st with
      | .head,.loop head _ _ => some head
      | .body,.loop _ _ loopBody => some loopBody
      | .yes,.branch _ t _ => some t
      | .no,.branch _ _ f => some f
      | _,_ => none
    instruction path index child

def inspect (id : Nat) (path : List (Nat × Arm)) (index : Nat) (which : Feature)
    (decoded : Option (List (Option TypedFn))) : Option Bool := do
  let f ← CoreDecode.program (← decoded) id
  let .letv _ (.binary op _ rhs) ← instruction path index f.body | none
  match which with
  | .wordConstant => return (match rhs with | .number .word _ => true | _ => false)
  | .addition => return (match op with | .add => true | _ => false)

theorem refused {id index : Nat} {path : List (Nat × Arm)} {which : Feature}
    {actual expected : Option (List (Option TypedFn))}
    (positive : inspect id path index which expected = some true)
    (changed : inspect id path index which actual = some false) : actual ≠ expected := by
  intro h
  rw [h,positive] at changed
  contradiction

end NativeProof.CoreMatch
