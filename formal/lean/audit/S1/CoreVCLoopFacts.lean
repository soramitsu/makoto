import CoreVCLoopCut

/-! The invariant list is proved in source order. Back-edge facts can
be used in the termination goal only after they are established. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def value (s : State) (e : Expr) := (eval s none e).getD 0

variable {f : Schema.Func} {p : Cursor} {s t : State} {ρ σ : Env}
    {site n : Nat} {label : String} {terms : List Term} {es : List Expr}
    {w : Cycle} {entry kept old now : List Term} {head back : Report}

theorem expressions (sc : Scoped p.path)
    (code : es.mapM (emitExpr p.path none) = some terms) :
    (∀ u ∈ terms, Within p.path.decls.length u) ∧
    ∀ {s : State} {ρ : Env}, Realizes p.path s ρ →
      (TrueAt s none es ↔ Holds terms ρ) ∧ terms.map (Term.val ρ) = es.map (value s) := by
  induction es generalizing terms with
  | nil => cases code; simp [TrueAt,Holds]
  | cons a rest ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at code
    obtain ⟨v,read,vs,tail,rfl⟩ := code
    obtain ⟨sv,get⟩ := source sc read
    obtain ⟨more,next⟩ := ih tail
    refine ⟨by simpa only [List.forall_mem_cons] using And.intro sv more,?_⟩
    intro s ρ active
    obtain ⟨claims,rank⟩ := next active
    constructor
    · simp only [TrueAt,Holds,List.forall_mem_cons,get active,Option.some.injEq]
      exact and_congr Iff.rfl claims
    · rw [List.map_cons,List.map_cons,rank]
      have hv : value s a = v.val ρ := by simp [value,get active]
      rw [hv]

theorem chained (valid : Valid (chain f site label p n terms))
    (real : Realizes p.path s ρ) : Holds terms ρ := by
  induction terms generalizing p n with
  | nil => simp [Holds]
  | cons t ts ih =>
    rw [chain] at valid
    have truth := discharge (valid _ List.mem_cons_self) real
    have base : Holds [t] ρ := by simpa [Holds] using truth
    intro v mem
    rcases List.mem_cons.mp mem with h | m
    · exact h.symm ▸ truth
    · exact ih (fun g h => valid g (List.mem_cons_of_mem _ h)) (learn real base) v m

structure Proven (f : Schema.Func) (w : Cycle) (p : Cursor) (entry : List Term)
    (head back : Report) (kept old now : List Term) : Prop where
  start : Valid (chain f w.site "invariant_entry" p 1 entry)
  keep : Valid (chain f w.site "invariant_preserved" back.out 1 kept)
  descent : (goal f w.site (back.out.learn kept).path "termination" (Tuple.descent now old)).valid
  guardGoals : Valid head.goals
  bodyGoals : Valid back.goals

theorem proven (valid : Valid (obligations f w p entry head back kept old now)) :
    Proven f w p entry head back kept old now := by
  obtain ⟨start,rest⟩ := valid_parts valid
  obtain ⟨keep,rest⟩ := valid_parts rest
  obtain ⟨descent,rest⟩ := valid_parts rest
  obtain ⟨h,b⟩ := valid_parts rest
  exact ⟨start,keep,descent _ List.mem_cons_self,h,b⟩

theorem back_edge {before : Cursor} (ok : Proven f w p entry head back kept old now)
    (sc : Scoped before.path) (after : Scoped back.out.path)
    (prior : w.rank.mapM (emitExpr before.path none) = some old)
    (post : w.invs.mapM (emitExpr back.out.path none) = some kept)
    (later : w.rank.mapM (emitExpr back.out.path none) = some now)
    (initial : Realizes before.path s ρ) (final : Realizes back.out.path t σ)
    (same : PrefixValues before.path ρ σ) :
    TrueAt t none w.invs ∧ Tuple.Less (w.rank.map (value t)) (w.rank.map (value s)) := by
  have inv := chained ok.keep final
  have down := discharge ok.descent (learn final inv)
  have lt := ((Tuple.descent_spec _ _ _).mp down).2
  have oldEq := ((expressions sc prior).2 (initial.stable sc same)).2
  have newEq := ((expressions after later).2 final).2
  rw [oldEq,newEq] at lt
  exact ⟨((expressions after post).2 final).1.mpr inv,lt⟩

theorem guard_scope {v : Term} {bit : Bool} (sc : Scoped p.path)
    (sv : Within p.path.decls.length v) : Scoped (p.learn [.eq v (.bool bit)]).path := by
  apply extend sc
  intro t m
  cases List.mem_singleton.mp m
  exact ⟨sv,trivial⟩

theorem guard_live {v : Term} {bit : Bool} (live : Realizes p.path s ρ)
    (eq : v.val ρ = if bit then 1 else 0) :
    Realizes (p.learn [.eq v (.bool bit)]).path s ρ := by
  apply learn live
  intro t m
  cases List.mem_singleton.mp m
  simp [Term.holds,Term.val,eq]

end Makoto.S1.CoreVC.Loop
