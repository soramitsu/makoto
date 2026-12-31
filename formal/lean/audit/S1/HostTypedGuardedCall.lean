import HostTypedGuardedDomain

/-! Use the same checked call rule inside equations and in the
    generated data terms. On success every original callee clause
    holds at the actual arguments, independently of the summary. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def Law (p : Schema.Program) (t : Table) (M : Meaning) (c : Call) :=
  ∀ {ys : List Int} {f g}, c.2 = ys.map Image.int → p.specFns[c.1]? = some g →
    t[c.1]? = some f → signature g ys.length = true → Admitted p M g ys →
    @Meaning.value M c.1 c.2 = .int (Form.run ys f)

def invoke (p : Schema.Program) (t : Table) (n : Nat) (facts : Rows)
    (i : Nat) (args : List Form) : Option Form := do
  let g ← p.specFns[i]?
  let f ← t[i]?
  guard (signature g args.length)
  let rs ← requirements n g args
  guard (implies facts rs)
  return f.apply args

variable {p : Schema.Program} {t : Table} {M : Meaning} {xs : List Int}
    {n i : Nat} {args : List Form} {rs : Rows} {f : Form}

theorem preserved (M : Meaning) (facts : Holds xs rs) (ok : invoke p t n rs i args = some f) :
    ∃ g k, p.specFns[i]? = some g ∧ t[i]? = some k ∧
      signature g (args.map (Form.run xs)).length = true ∧
      Admitted p M g (args.map (Form.run xs)) ∧ f = k.apply args := by
  simp only [invoke,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨g,idx,k,row,_,sig,goal,guards,_,hit,rfl⟩ := ok
  exact ⟨g,k,idx,row,by simpa only [List.length_map] using sig,
    (exactDomain p M guards xs).mpr (implied facts hit),rfl⟩

theorem applied (facts : Holds xs rs) (ok : invoke p t n rs i args = some f)
    {values : List Image} (same : values = (args.map (Form.run xs)).map Image.int)
    (law : Law p t M (i,values)) :
    @Meaning.value M i values = .int (Form.run xs f) := by
  obtain ⟨g,k,idx,row,sig,pre,rfl⟩ := preserved M facts ok
  rw [Form.substitution]
  exact law same idx row sig pre

def Prior (p : Schema.Program) (t : Table) (M : Meaning) (u : Groups.Scheme)
    (i : Nat) (ys : List Image) :=
  ∀ c, Groups.Less p u c (i,ys) → Law p t M c

theorem earlier {u : Groups.Scheme} {j : Nat} {ys : List Image}
    {s : Groups.State} {v : View} {es : List Spec}
    (facts : Holds xs rs) (prior : Prior p t M u j ys)
    (scope : Groups.Scope p j ys s v) (edge : Groups.edge p u j s i es = true)
    (same : @means M p v es = (args.map (Form.run xs)).map Image.int)
    (ok : invoke p t n rs i args = some f) :
    @Meaning.value M i (@means M p v es) = .int (Form.run xs f) :=
  applied facts ok same (prior _ (Groups.earlier (M := M) scope edge))

#print axioms preserved
#print axioms applied
#print axioms earlier
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
