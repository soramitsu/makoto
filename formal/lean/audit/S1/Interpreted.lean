import Expressions
import Addition

/- Interpret the raw, position-bound formulas with the same expression
semantics used for declarations. The theorem is for every term and
hypothesis list in the decoder's grammar, including contradictory lists. -/
namespace Makoto.S1.Production

open Expressions
abbrev Env := Int × Int × Int

def Expr.term : Expr → Expressions.Expr Env Int
  | .var i => .read fun (x,y,t) => if i.val = 0 then x else if i.val = 1 then y else t
  | .int n => .read fun _ => n
  | .add l r => .strict (pair l.term r.term) (fun _ => True) (fun (x,y) => x+y)

def Fact.term : Fact → Expressions.Expr Env Prop
  | .le a b => .strict (pair a.term b.term) (fun _ => True) (fun (x,y) => x ≤ y)
  | .eq a b => .strict (pair a.term b.term) (fun _ => True) (fun (x,y) => x = y)
  | .both a b => .branch a.term b.term (.read fun _ => False)
  | .neg f => .strict f.term (fun _ => True) Not

theorem term_value (e : Expr) (s : Context Env) :
    wd s e.term ∧ value s e.term = e.eval s.current.1 s.current.2.1 s.current.2.2 := by
  induction e with
  | var | int => exact ⟨trivial,rfl⟩
  | add l r left right =>
    simp [Expr.term,Expr.eval,pair,wd,value,left.1,left.2,right.1,right.2]

theorem fact_value (e : Fact) (s : Context Env) :
    wd s e.term ∧ (value s e.term ↔ e.holds s.current.1 s.current.2.1 s.current.2.2) := by
  induction e with
  | le a b | eq a b =>
    simp [Fact.term,Fact.holds,pair,wd,value,(term_value a s).1,(term_value a s).2,
      (term_value b s).1,(term_value b s).2]
  | both a b left right =>
    simp [Fact.term,Fact.holds,wd,value,left.1,left.2,right.1,right.2]
  | neg a ih => simp [Fact.term,Fact.holds,wd,value,ih.1,ih.2]

def Evaluates (gs : List Goal) :=
  ∀ g ∈ gs, ∀ s : Context Env, (∀ h ∈ g.hyps, Expressions.eval s h.term True) → Expressions.eval s g.claim.term True

theorem interprets (e : Fact) (s : Context Env) :
    Expressions.eval s e.term True ↔ e.holds s.current.1 s.current.2.1 s.current.2.2 := by
  rw [Expressions.exact]
  simp [(fact_value e s).1,(fact_value e s).2]

theorem evaluated_iff (gs : List Goal) : Evaluates gs ↔ Valid gs := by
  constructor
  · intro h g mem x y t hyps
    let s : Context Env := ⟨(x,y,t),(x,y,t)⟩
    exact (interprets _ s).mp (h g mem s (fun f i => (interprets _ s).mpr (hyps f i)))
  · intro h g mem s hyps
    exact (interprets _ s).mpr (h g mem _ _ _ (fun f i => (interprets _ s).mp (hyps f i)))

theorem interpreted_correct (p : Program) :
    Evaluates (generate p) ↔ Correct (program p) :=
  (evaluated_iff _).trans (generator_correct p)

end Makoto.S1.Production
