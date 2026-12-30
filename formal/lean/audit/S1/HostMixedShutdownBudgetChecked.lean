import HostMixedShutdownBudgetScan

/-! Recover a budget certificate for every successfully scanned block.
    Branch choice, payload values and short write lengths never enter
    the checker. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

variable {go : Visit}
theorem extraFits (ok : Sound p go) (ran : extra p go i d stmt = some n) :
    Fits p i (plan p a stmt) n d := by
  obtain ⟨kind,site,span⟩ := stmt
  cases kind <;> simp only [extra,plan] at ran ⊢
  case If =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
    obtain ⟨_,left,_,right,same⟩ := ran
    cases same
    split
    · exact .stop (by decide) (by decide)
    split
    · exact .enter (ok _ _ _ _ left) (Nat.le_max_left _ _)
    exact .enter (ok _ _ _ _ right) (Nat.le_max_right _ _)
  case While =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
    obtain ⟨_,cap,_,head,_,body,same⟩ := ran
    cases same
    exact .loop cap (ok _ _ _ _ head) (ok _ _ _ _ body)
  case Call => exact invokeFits ok ran
  case WithLock => exact invokeFits ok ran
  case Break j =>
    cases j with
    | zero => exact .jump
    | succ => contradiction
  all_goals try contradiction
  all_goals
    first | unfold atom | skip
    repeat' first | split | unfold atom
    all_goals first | exact .next | exact .ret | exact .stop (by decide) (by decide)

theorem scanned (p : Program) (fuel : Nat) : Sound p (scan p fuel) := by
  induction fuel with
  | zero =>
    intro i d xs n ran
    rw [scan] at ran
    contradiction
  | succ h ih =>
    intro i d xs n ran
    cases xs with
    | nil =>
      rw [scan] at ran
      cases ran
      exact .nil
    | cons x xs =>
      rw [scan] at ran
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
      obtain ⟨_,first,_,rest,same⟩ := ran
      cases same
      exact .cons (fun _ => extraFits ih first) (ih _ _ _ _ rest)

#print axioms extraFits
#print axioms scanned
end Makoto.S1.Raw.EchoBudget
