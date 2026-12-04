import audit.NativeProof.RuntimeCall

/-! Successful source control flow for the contracts-disabled kernel. The
continuation theorem is parametric in the evaluator program and remaining
code. Costs count Core evaluator control transitions, not Rust resource ticks. -/
namespace NativeProof.RuntimeControl
open CoreExec TypeErasure RuntimeFrame

inductive Exit where | normal (s : Slots) | returned (v : Value) (s : Slots)

def finish (p : Nat → Option Fn) (fuel : Nat) (tail : List Stmt) : Exit → Option (Val × Frame)
  | .normal s => run p fuel (erase s) tail
  | .returned v s => some (v.erase, erase s)

/-- At any path budget for the continuation, running this block first costs
the fixed extra budget and then continues, unless it returns early. -/
def Continues (p : Nat → Option Fn) (block : List Stmt) (s : Slots) (out : Exit) (cost : Nat) :=
  ∀ fuel tail, run p (fuel+cost) (erase s) (block ++ tail) = finish p fuel tail out

theorem empty (p : Nat → Option Fn) (s : Slots) : Continues p [] s (.normal s) 0 :=
  fun _ _ => rfl

theorem then_normal (first : Continues p a s (.normal next) n)
    (second : Continues p b next out m) : Continues p (a ++ b) s out (m+n) := by
  intro fuel tail
  rw [List.append_assoc, ← Nat.add_assoc, first]
  exact second fuel tail

theorem then_return (first : Continues p a s (.returned val endState) n) :
    Continues p (a ++ b) s (.returned val endState) n := by
  intro fuel tail
  rw [List.append_assoc, first]
  rfl

theorem ret (p : Nat → Option Fn) (s : Slots) (o : TOp) (v : Value)
    (readValue : o.typed (read s) = some v) : Continues p [.ret o.erase] s (.returned v s) 1 := by
  intro fuel tail
  have h := (operand_commutes (read s) (erase s) (slot_relation s) o).symm
  rw [readValue] at h
  simp [run, h, finish]

private theorem branch_eval (p : Nat → Option Fn) (fuel : Nat) (fr : Frame) (c : Operand)
    (yes no tail : List Stmt) (b : Bool) (test : operand fr c = some (.flag b)) :
    run p (fuel+1) fr (.branch c yes no :: tail) =
      run p fuel fr ((if b then yes else no) ++ tail) := by
  simp only [run, test]
  cases b <;> rfl

theorem select (truth : Bool) (cond : Operand) (s : Slots) (yes no : List Stmt)
    (test : operand (erase s) cond = some (.flag truth))
    (exec : Continues p (if truth then yes else no) s out n) :
    Continues p [.branch cond yes no] s out (n+1) := by
  intro fuel tail
  rw [← Nat.add_assoc]
  change run p (fuel+n+1) (erase s) (.branch cond yes no :: tail) = _
  rw [branch_eval _ _ _ _ _ _ _ _ test]
  exact exec _ _

/-- A Rust block can return from the evaluation of the loop head, exit when
the test is false, return from the body, or execute another full iteration.
These constructors record only successful subcomputations; a divergent
loop or resource fault supplies no finite return trace. -/
inductive Loop (p : Nat → Option Fn) (head : List Stmt) (cond : Operand) (body : List Stmt) :
    Slots → Exit → Nat → Prop
  | headReturn (h : Continues p head s (.returned v t) n) : Loop p head cond body s (.returned v t) (n+1)
  | stop (h : Continues p head s (.normal mid) n)
      (test : operand (erase mid) cond = some (.flag false)) :
      Loop p head cond body s (.normal mid) (1+n+1)
  | bodyReturn (h : Continues p head s (.normal mid) n)
      (test : operand (erase mid) cond = some (.flag true))
      (b : Continues p body mid (.returned v t) m) :
      Loop p head cond body s (.returned v t) (m+1+n+1)
  | more (h : Continues p head s (.normal mid) n)
      (test : operand (erase mid) cond = some (.flag true)) (b : Continues p body mid (.normal next) m)
      (again : Loop p head cond body next out k) :
      Loop p head cond body s out (k+m+1+n+1)

/-- For every finite number of iterations, all four Rust exit shapes agree
with the erased evaluator and propagate exactly the correct caller frame and
return value, independently of the code that follows the loop. -/
theorem loop_continues {cond : Operand} (path : Loop p head cond body s out k) :
    Continues p [.loop head cond body] s out k := by
  induction path with
  | headReturn h =>
    intro fuel tail
    rw [← Nat.add_assoc]
    change run p _ _ (head ++ _) = _
    exact h _ _
  | stop h test =>
    intro fuel tail
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    change run p _ _ (head ++ _) = _
    rw [h]
    change run p (fuel+1) _ (.branch _ _ _ :: _) = _
    rw [branch_eval _ _ _ _ _ _ _ _ test]
    rfl
  | bodyReturn h test b =>
    intro fuel tail
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    change run p _ _ (head ++ _) = _
    rw [h]
    change run p (fuel+(_+1)) _ (.branch _ _ _ :: _) = _
    rw [← Nat.add_assoc]
    rw [branch_eval _ _ _ _ _ _ _ _ test]
    simp only [if_true, List.append_assoc]
    exact b _ _
  | more h test b _ ih =>
    intro fuel tail
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    change run p _ _ (head ++ _) = _
    rw [h]
    change run p (fuel+(_+1)) _ (.branch _ _ _ :: _) = _
    rw [← Nat.add_assoc]
    rw [branch_eval _ _ _ _ _ _ _ _ test]
    simp only [if_true, List.append_assoc]
    rw [← Nat.add_assoc, b]
    exact ih _ _

end NativeProof.RuntimeControl
