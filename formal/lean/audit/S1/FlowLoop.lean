import FlowCut
import FlowCall

namespace Makoto.S1.Bridge.Emit

variable {f : Proc} {p back : Cursor} {site : Nat} {qs : List Formula} {ts : List Term}
    {s u : State} {ρ σ : Env} {rank : Formula} {old now : Term}

theorem Typed.actual {path : Path} (typed : Typed f s) (real : Realizes path s ρ) :
    ∀ i t, path.vars i = some t → s i = some (t.val ρ) ∧ wf (t.val ρ) := by
  intro i t h
  have value := real.2.2 _ _ h
  obtain ⟨b,_,ok⟩ := typed i _ value
  refine ⟨value,?_⟩
  cases b
  · exact ok
  · simp [fits] at ok
    unfold wf
    omega

theorem loop_entry (typed : Typed f s) (real : Realizes p.path s ρ)
    (compiled : qs.mapM (expr p.path.vars none) = some ts)
    (valid : Valid ((bundle p f site "invariant_entry" ts true).supply.raised.map Prod.snd)) :
    clauses s none qs :=
  (expr_list (v := none) (typed.actual real) (by simp) compiled).mpr
    (bundle_holds valid real.1 real.2.1)

theorem loop_head (typed : Typed f s) (real : Realizes p.path s ρ) (scope : Scoped p.path)
    (compiled : qs.mapM (expr p.path.vars none) = some ts) (invariants : clauses s none qs) :
    Scoped (p.learn ts).path ∧ Realizes (p.learn ts).path s ρ := by
  have more := expr_list_scoped scope.2 (by simp) compiled
  have facts := (expr_list (v := none) (typed.actual real) (by simp) compiled).mp invariants
  refine ⟨⟨?_,scope.2⟩,real.1,?_,real.2.2⟩
  · intro q m
    exact (List.mem_append.mp m).elim (scope.1 q) (more q)
  · intro q m
    exact (List.mem_append.mp m).elim (real.2.1 q) (facts q)

-- The last goal may use the previous preservation results, but the
-- first preservation goal has no such premise.
private theorem history (p : Cursor) (f : Proc) (site : Nat) (kind : String) (ts : List Term) :
    (bundle p f site kind ts true).path = (p.learn ts).path := by
  have aux (xs : List (Term × Nat)) (t : Cursor) :
      (xs.foldl (fun x (a,i) => (x.raise f site kind a (i+1)).learn [a]) t).path =
        (t.learn (xs.map Prod.fst)).path := by
    induction xs generalizing t with
    | nil => simp [Cursor.learn]
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      simp [Cursor.learn,Cursor.raise]
  simpa [bundle] using aux ts.zipIdx p

theorem back_valid (finish : Realizes back.path u σ) (finalType : Typed f u)
    (compiled : qs.mapM (expr back.path.vars none) = some ts)
    (after : expr back.path.vars none rank = some now)
    (valid : Valid ((backEdge back f site ts old now).supply.raised.map Prod.snd)) :
    clauses u none qs ∧ defined u none rank ∧
      0 ≤ old.val σ ∧ eval u none rank < old.val σ := by
  let kept := bundle back f site "invariant_preserved" ts true
  have prefixGoals : Valid (kept.supply.raised.map Prod.snd) := by
    intro g m
    apply valid
    rw [backEdge,Cursor.raise,List.map_append]
    exact List.mem_append_left _ m
  have facts := bundle_holds prefixGoals finish.1 finish.2.1
  have restored := (expr_list (v := none) (finalType.actual finish) (by simp) compiled).mpr facts
  obtain ⟨later,h₁⟩ := expr_sound (v := none) (finalType.actual finish) (by simp) after
  refine ⟨restored,later,?_⟩
  unfold backEdge Cursor.raise at valid
  rw [List.map_append] at valid
  have last := valid _ (List.mem_append_right _ List.mem_cons_self) σ
  simp only [history,Cursor.learn] at last
  have goal := last finish.1 (fun t m =>
    (List.mem_append.mp m).elim (finish.2.1 t) (facts t))
  simpa [Term.holds,Term.val,h₁] using goal

theorem loop_back (scope : Scoped p.path) (start : Realizes p.path s ρ)
    (initialType : Typed f s) (finish : Realizes back.path u σ) (finalType : Typed f u)
    (stable : ∀ i, i < p.path.decls.length → ρ i = σ i)
    (compiled : qs.mapM (expr back.path.vars none) = some ts)
    (prior : expr p.path.vars none rank = some old)
    (after : expr back.path.vars none rank = some now)
    (valid : Valid ((backEdge back f site ts old now).supply.raised.map Prod.snd)) :
    clauses u none qs ∧ defined s none rank ∧ defined u none rank ∧
      0 ≤ eval s none rank ∧ eval u none rank < eval s none rank := by
  obtain ⟨before,h₀⟩ := expr_sound (v := none) (initialType.actual start) (by simp) prior
  obtain ⟨restored,later,facts⟩ := back_valid finish finalType compiled after valid
  rw [← (expr_scoped scope.2 (by simp) prior).stable stable,h₀] at facts
  exact ⟨restored,before,later,facts⟩

end Makoto.S1.Bridge.Emit
