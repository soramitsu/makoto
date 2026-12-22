import LoanVacancyStep

/-! Relate the two executions at every transition, including pending
calls with no matching return yet. The order of restoration may change
at every transition. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 6000000

def execute (p : Schema.Program) (d : Sequence.Env) (r : Route)
    (choose : Schedule) (c : Config) : Nat → Option Config
  | 0 => some c
  | k+1 => do
    let pre ← execute p d r choose c k
    return (← next p d r (choose k) pre).2

inductive Path (p : Schema.Program) (d : Sequence.Env) (r : Route) (c : Config) :
    Nat → Config → Prop where
  | nil : Path p d r c 0 c
  | snoc {j b z l o} : Path p d r c j b → Allowed o →
      next p d r o b = some (l,z) → Path p d r c (j+1) z

variable {p : Schema.Program} {d : Sequence.Env} {r : Route} {choose : Schedule}
  {allow : Nat → Prop} {root : Active} {f : Proc} {t : Bridge.State}
  {u : Frame} {a : Machine.Config} {n j : Nat} {c b : Config}

theorem paths (h : Total p d r allow root f a t n u) :
    Path p d r (initial a root) j c ↔
      ∃ z, Prefix p d r (initial a root) j z ∧ c = physical z := by
  constructor
  · intro path
    induction path with
    | nil => exact ⟨_,.nil,rfl⟩
    | @snoc k before after label order _ ok got ih =>
      obtain ⟨z,prev,rfl⟩ := ih
      rcases (h.progress _ _ prev).2.2 with ⟨_,rfl,_⟩ | ⟨_,l,w,st⟩
      · contradiction
      obtain ⟨_,_⟩ := Prod.mk.inj (Option.some.inj (got.symm.trans (edge st ok)))
      subst_vars
      exact ⟨_,.snoc prev ok (st.orders order ok),rfl⟩
  · rintro ⟨z,prev,rfl⟩
    induction prev with
    | nil => exact .nil
    | snoc older ok st ih =>
      exact .snoc ih ok (edge (h.every older ok st) ok)

theorem progress (h : Total p d r allow root f a t n u)
    (path : Path p d r (initial a root) j c) :
    Vacant c ∧ Machine.Prefix p a j c.scalar ∧
    ((j = n ∧ c = last root t u ∧ ∀ o, next p d r o c = none) ∨
     (j < n ∧ ∃ z l w, c = physical z ∧ Edge p d r z l w ∧
        ∀ o, Allowed o → next p d r o c = some (l, physical w))) := by
  obtain ⟨z,prev,rfl⟩ := (paths h).mp path
  refine ⟨empty z,prev.project,?_⟩
  rcases (h.progress _ _ prev).2.2 with ⟨eq,rfl,_⟩|⟨lt,l,w,st⟩
  · exact .inl ⟨eq,rfl,fun _ => rfl⟩
  · exact .inr ⟨lt,_,l,w,rfl,st,fun _ => edge st⟩

theorem agree (h : Total p d r allow root f a t n u)
    (left : Path p d r (initial a root) j c)
    (right : Path p d r (initial a root) j b) : c = b := by
  obtain ⟨z,one,rfl⟩ := (paths h).mp left
  obtain ⟨w,two,rfl⟩ := (paths h).mp right
  exact congrArg physical (h.deterministic _ _ _ one two)

theorem follows (h : Total p d r allow root f a t n u) (ok : Permitted choose) :
    execute p d r choose (initial a root) j =
      (follow p d r choose (initial a root) j).map physical := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [execute,follow,ih]
    cases ran : follow p d r choose (initial a root) k with
    | none => rfl
    | some z =>
      have earlier := chosen ok ran
      rcases (h.progress _ _ earlier).2.2 with ⟨_,rfl,_⟩ | ⟨_,l,w,st⟩
      · rfl
      · simp [edge st (ok k),st.orders _ (ok k)]

theorem total (h : Total p d r allow root f a t n u) (ok : Permitted choose) :
    Path p d r (initial a root) n (last root t u) ∧
    execute p d r choose (initial a root) n = some (last root t u) ∧
    ∀ j > n, execute p d r choose (initial a root) j = none := by
  obtain ⟨done,stop⟩ := h.schedules ok
  refine ⟨(paths h).mpr ⟨_,h.complete,rfl⟩,?_,fun j bound => ?_⟩
  · rw [follows h ok,done]; rfl
  rw [follows h ok,stop j bound]; rfl

end Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
