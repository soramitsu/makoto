import CoreVCCallTable

/-! Removing the dynamic call precondition test preserves every successful
run. Independently increasing either execution budget does too. The
interpreter does not inspect ranks, symbolic paths or proof receipts. -/
namespace Makoto.S1.CoreVC.Calls
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def direct (ds : Schema.Program) (m : Nat) : Nat → Runner
  | 0,_,_ => none
  | d+1,i,args => do
    let f ← ds.fns[i]?
    let b ← body f
    let s ← execute (direct ds m d) f m b.stmts (initial args)
    let v ← eval s none b.result
    return (s,v)

def Extends (old new : Runner) :=
  ∀ {j args out}, old j args = some out → new j args = some out

variable {ds : Schema.Program} {r : Rank} {i n m depth more : Nat} {old new : Runner}
  {f : Schema.Func} {s t : State} {inv : Inventory}

private theorem tick {op : Sum Action Site}
    (sup : Extends old new)
    (ih : ∀ {stmts u v}, execute old f n stmts u = some v → execute new f m stmts u = some v)
    (done : step old f (execute old f n) op s = some t) :
    step new f (execute new f m) op s = some t := by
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
    (budget : n ≤ m) (done : execute old f n stmts s = some t) :
    execute new f m stmts s = some t := by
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
        exact Option.bind_eq_some_iff.mpr ⟨op,read,
          Option.bind_eq_some_iff.mpr ⟨u,tick sup (fun h => ih le h) first,ih le last⟩⟩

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
          Option.bind_eq_some_iff.mpr ⟨s,execute_extends checked budget done,final⟩⟩⟩⟩
      · rw [direct]
        exact Option.bind_eq_some_iff.mpr ⟨f,pos,Option.bind_eq_some_iff.mpr ⟨b,read,
          Option.bind_eq_some_iff.mpr ⟨s,execute_extends erased budget done,final⟩⟩⟩

def Correct (ds : Schema.Program) (r : Rank) (n i : Nat) (f : Schema.Func) :=
  ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
    ∃ t x, Answer f b args t x ∧ ∀ m d, n ≤ m → r i < d →
      dispatch ds m d i args = some (t,x) ∧ direct ds m d i args = some (t,x)

def Checked (ds : Schema.Program) (r : Rank) (n : Nat) :=
  header ds = true ∧ ∀ i f, ds.fns[i]? = some f →
    if i < 5 then builtin i f = true
    else if ds.entry == some i then unitEntry f = true
    else ordinary f = true ∧ Correct ds r n i f

theorem sound (ok : accepts ds r n inv = true) (valid : Valid inv.goals) :
    Checked ds r n := by
  have all := complete (exact_inventory ok).2.1 valid
  refine ⟨all.1,?_⟩
  intro i f pos
  have h := all.2 i f pos
  by_cases ge : i < 5
  · rw [if_pos ge] at h ⊢
    exact h
  · rw [if_neg ge] at h ⊢
    by_cases notMain : (ds.entry == some i) = true
    · rw [if_pos notMain] at h ⊢
      exact h
    · rw [if_neg notMain] at h ⊢
      obtain ⟨b,read,callable⟩ := stack all (Nat.le_refl n) (r i + 1)
        (Nat.lt_succ_self _) (Nat.le_of_not_gt ge) (fun eq => notMain (beq_iff_eq.mpr eq)) pos
      refine ⟨h.1,b,read,?_⟩
      intro args adm
      obtain ⟨t,x,done,ans⟩ := callable args adm
      refine ⟨t,x,ans,?_⟩
      intro m d budget stackBudget
      obtain ⟨c,e⟩ := stable ds budget (Nat.succ_le_of_lt stackBudget)
      exact ⟨c done,e done⟩

theorem from_bytes {bytes : Windows.CoreBytes.Bytes}
    (read : Windows.CoreBytes.Projected bytes Schema.decode ds)
    (ok : accepts ds r n inv = true) (valid : Valid inv.goals) :
    ∀ q, Windows.CoreBytes.Projected bytes Schema.decode q → Checked q r n := by
  intro q again
  cases read.unique again
  exact sound ok valid

#print axioms stack
#print axioms stable
#print axioms from_bytes
end Makoto.S1.CoreVC.Calls
