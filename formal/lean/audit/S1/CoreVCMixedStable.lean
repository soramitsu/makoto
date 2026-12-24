import CoreVCMixed

/-! A larger loop or call budget cannot invalidate a successful run.
The same holds when entry contract monitoring is omitted. -/
namespace Makoto.S1.CoreVC.Calls.Mixed
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {ds : Schema.Program} {i n m d e depth more : Nat} {old new : Runner}
  {f : Schema.Func} {s t : State} {w : Loop.Cycle}

private theorem loop_extends {a b : Block}
    (ih : ∀ {code u v}, a code u = some v → b code u = some v)
    (bound : d ≤ e) (done : iterate a w d s = some t) : iterate b w e s = some t := by
  induction d generalizing s e with
  | zero => contradiction
  | succ d next =>
    cases e with
    | zero => omega
    | succ e =>
      rw [iterate] at done ⊢
      obtain ⟨u,h,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨x,test,done⟩ := Option.bind_eq_some_iff.mp done
      refine Option.bind_eq_some_iff.mpr ⟨u,ih h,Option.bind_eq_some_iff.mpr ⟨x,test,?_⟩⟩
      split at done <;> rename_i cond
      · rw [if_pos cond]; exact done
      · rw [if_neg cond]
        obtain ⟨y,g,done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨v,body,last⟩ := Option.bind_eq_some_iff.mp done
        exact Option.bind_eq_some_iff.mpr ⟨y,g,Option.bind_eq_some_iff.mpr
          ⟨v,ih body,next (Nat.le_of_succ_le_succ bound) last⟩⟩

private theorem tick {op : Sum Action Site}
    (sup : Extends old new)
    (ih : ∀ {stmts u v}, execute old f d n stmts u = some v → execute new f e m stmts u = some v)
    (done : step old f (execute old f d n) op s = some t) :
    step new f (execute new f e m) op s = some t := by
  cases op with
  | inr c =>
    rw [step,call] at done ⊢
    obtain ⟨args,seen,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨out,ran,ok⟩ := Option.bind_eq_some_iff.mp done
    exact Option.bind_eq_some_iff.mpr ⟨args,seen,
      Option.bind_eq_some_iff.mpr ⟨out,sup ran,ok⟩⟩
  | inl a =>
    cases a with
    | write | check => exact done
    | branch e yes no =>
      rw [step,perform] at done ⊢
      obtain ⟨x,seen,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨u,check,ok⟩ := Option.bind_eq_some_iff.mp done
      exact Option.bind_eq_some_iff.mpr ⟨x,seen,
        Option.bind_eq_some_iff.mpr ⟨u,check,ih ok⟩⟩

theorem execute_extends {stmts : List Schema.Stmt} (sup : Extends old new)
    (ticks : d ≤ e) (budget : n ≤ m) (done : execute old f d n stmts s = some t) :
    execute new f e m stmts s = some t := by
  induction n generalizing stmts s t m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have le := Nat.le_of_succ_le_succ budget
      cases stmts with
      | nil => exact done
      | cons a tail =>
        rw [execute] at done ⊢
        obtain ⟨op,read,done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨u,first,last⟩ := Option.bind_eq_some_iff.mp done
        refine Option.bind_eq_some_iff.mpr ⟨op,read,
          Option.bind_eq_some_iff.mpr ⟨u,?_,ih le last⟩⟩
        cases op with
        | basic a => exact tick sup (fun h => ih le h) first
        | cycle w => exact loop_extends (fun h => ih le h) ticks first

theorem stable (ds : Schema.Program) (budget : n ≤ m) (stackBudget : depth ≤ more) :
    Extends (dispatch ds n depth) (dispatch ds m more) ∧
    Extends (dispatch ds n depth) (direct ds m more) := by
  induction depth generalizing more with
  | zero => constructor <;> intro _ _ _ h <;> contradiction
  | succ d ih =>
    cases more with
    | zero => omega
    | succ k =>
      obtain ⟨checked,erased⟩ := ih (Nat.le_of_succ_le_succ stackBudget)
      constructor <;> intro i args out ran <;> rw [dispatch] at ran <;>
        obtain ⟨f,pos,ran⟩ := Option.bind_eq_some_iff.mp ran <;>
        obtain ⟨b,read,ran⟩ := Option.bind_eq_some_iff.mp ran <;>
        obtain ⟨_,test,ran⟩ := Option.bind_eq_some_iff.mp ran <;>
        obtain ⟨s,done,final⟩ := Option.bind_eq_some_iff.mp ran
      · rw [dispatch]
        exact Option.bind_eq_some_iff.mpr ⟨f,pos,Option.bind_eq_some_iff.mpr ⟨b,read,
          Option.bind_eq_some_iff.mpr ⟨_,test,
          Option.bind_eq_some_iff.mpr ⟨s,execute_extends checked (Nat.le_of_succ_le_succ stackBudget) budget done,final⟩⟩⟩⟩
      · rw [direct]
        exact Option.bind_eq_some_iff.mpr ⟨f,pos,Option.bind_eq_some_iff.mpr ⟨b,read,
          Option.bind_eq_some_iff.mpr ⟨s,execute_extends erased (Nat.le_of_succ_le_succ stackBudget) budget done,final⟩⟩⟩

def Runs (ds : Schema.Program) (i : Nat) (args : List Int) (out : State × Int) :=
  ∃ m d, dispatch ds m d i args = some out ∨ direct ds m d i args = some out

theorem extends_direct (ds : Schema.Program) (budget : n ≤ m) (stackBudget : depth ≤ more) :
    Extends (direct ds n depth) (direct ds m more) := by
  induction depth generalizing more with
  | zero => intro _ _ _ h; contradiction
  | succ d ih =>
    cases more with
    | zero => omega
    | succ k =>
      intro i args out ran
      rw [direct] at ran ⊢
      obtain ⟨f,pos,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨b,read,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨s,done,final⟩ := Option.bind_eq_some_iff.mp ran
      have h := execute_extends (ih (Nat.le_of_succ_le_succ stackBudget)) (Nat.le_of_succ_le_succ stackBudget) budget done
      exact Option.bind_eq_some_iff.mpr ⟨f,pos,Option.bind_eq_some_iff.mpr ⟨b,read,
        Option.bind_eq_some_iff.mpr ⟨s,h,final⟩⟩⟩

variable {args : List Int} {u v : State × Int}

theorem unmonitored (h : Runs ds i args u) :
    ∃ n d, direct ds n d i args = some u := by
  obtain ⟨n,d,done⟩ := h
  exact ⟨n,d,done.elim ((stable ds (Nat.le_refl _) (Nat.le_refl _)).2) id⟩

theorem deterministic (a : Runs ds i args u) (b : Runs ds i args v) : u = v := by
  obtain ⟨n,d,left⟩ := unmonitored a
  obtain ⟨m,e,right⟩ := unmonitored b
  have f := extends_direct ds (Nat.le_max_left n m) (Nat.le_max_left d e) left
  have g := extends_direct ds (Nat.le_max_right n m) (Nat.le_max_right d e) right
  exact Option.some.inj (f.symm.trans g)

#print axioms stable
#print axioms deterministic
end Makoto.S1.CoreVC.Calls.Mixed
