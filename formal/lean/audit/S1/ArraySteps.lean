import ArrayGoals

/-! Compute the caller's temporary locals in statement order. Extend the
interpretation only above the current context, so each obligation can use
exactly its earlier facts. No endpoint bounds are assumed for this run. -/
namespace Makoto.S1.ArrayCall
open Projection

def Agree (n : Nat) (ρ τ : Env) :=
  ρ.lists = τ.lists ∧ ρ.pairs = τ.pairs ∧ ρ.flags = τ.flags ∧ ρ.options = τ.options ∧
  ∀ i, i < n → ρ.ints i = τ.ints i

variable {c : Context} {ρ τ : Env} {b : Step} {bs : List Step} {j : Nat}

private theorem scoped_eval {k : Kind} {xs : List Decl} {e : E k} {inner : Bool}
    (agree : Agree xs.length ρ τ) (h : e.scoped xs inner = true) (w : Int) :
    e.eval ρ w = e.eval τ w := by
  induction e generalizing w inner <;> simp only [E.scoped,Bool.and_eq_true] at h <;>
    simp only [E.eval,agree.1,agree.2.1,agree.2.2.1,agree.2.2.2.1]
  case iv i =>
    apply agree.2.2.2.2
    apply Classical.byContradiction
    intro hi
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
  case every e ih => exact propext (forall_congr' fun i => Iff.of_eq (ih h.2 i))
  all_goals grind

def assign (ρ : Env) (d : Nat) (x : Int) : Env :=
  {ρ with ints := fun i => if i = d then x else ρ.ints i}

def Step.run (ρ : Env) : Step → Env
  | .range d l h _ => assign (assign ρ d (ρ.ints l)) (d+1) (ρ.ints h)
  | .index d i _ => assign ρ d (ρ.ints i)
  | .add d i k _ => assign ρ d (ρ.ints i + k)
  | .sub d i k _ => assign ρ d (ρ.ints i - k)

def Step.fresh (c : Context) : Step → Bool
  | .range d l h _ => d == c.vars.length && decide (l < d) && decide (h < d) &&
      decide (word 64 (.iv l) ∈ c.facts) && decide (word 64 (.iv h) ∈ c.facts)
  | .index d i _ | .add d i _ _ | .sub d i _ _ =>
      d == c.vars.length && decide (i < d) && decide (word 64 (.iv i) ∈ c.facts)

def ordered (c : Context) : List Step → Bool
  | [] => true
  | b :: bs => (c.facts.all (fun t => t.scoped c.vars false)) &&
      b.fresh c && ordered (c.next b) bs

theorem valid_append {a b : List Row} : Valid (a ++ b) ↔ Valid a ∧ Valid b := by
  simp [Valid,or_imp,forall_and]

theorem Step.preserves (fresh : b.fresh c = true) :
    Agree c.vars.length ρ (b.run ρ) := by
  cases b <;> simp [Agree,run,assign,Step.fresh] at * <;> grind

theorem Step.established (fresh : b.fresh c = true) (facts : Holds ρ c.facts)
    (checked : Valid (b.goals c j)) : Holds (b.run ρ) b.more := by
  have wf (i : Nat) (m : word 64 (.iv i) ∈ c.facts) : Word 64 (ρ.ints i) :=
    (word_iff _ _ _).mp (facts _ m)
  cases b with
  | range d l h t =>
    obtain ⟨ha,hs⟩ := valid_cons.mp checked
    have lo : ρ.ints l ≤ ρ.ints h := ha ρ facts
    have hi : ρ.ints h ≤ (ρ.lists 0).length := (valid_cons.mp hs).1 ρ facts
    simp only [Step.fresh,Bool.and_eq_true,decide_eq_true_eq] at fresh
    obtain ⟨⟨⟨⟨_,hl⟩,hh⟩,ml⟩,mh⟩ := fresh
    simp [more,bindNum,holds_cons,holds_nil,word_iff,run,assign,E.eval,
      Nat.ne_of_lt hl,Nat.ne_of_lt hh,show l ≠ d+1 by omega,show h ≠ d+1 by omega,
      lo,hi,wf _ ml,wf _ mh,Makoto.Seq.len]
  | index d i t =>
    have hi : ρ.ints i < (ρ.lists 0).length := (valid_cons.mp checked).1 ρ facts
    simp only [Step.fresh,Bool.and_eq_true,decide_eq_true_eq] at fresh
    simp [more,bindNum,holds_cons,holds_nil,word_iff,run,assign,E.eval,
      Nat.ne_of_lt fresh.1.2,wf _ fresh.2,hi,Makoto.Seq.len]
  | add d i k t | sub d i k t =>
    have ok := (valid_cons.mp checked).1 ρ facts
    simp only [Step.fresh,Bool.and_eq_true,decide_eq_true_eq] at fresh
    simp [more,bindNum,holds_cons,holds_nil,word_iff,run,assign,E.eval,
      Nat.ne_of_lt fresh.1.2]
    exact (word_iff _ _ _).mp ok

theorem run_steps (order : ordered c bs = true) (facts : Holds ρ c.facts)
    (checked : Valid (checks c j bs)) :
    Agree c.vars.length ρ (bs.foldl Step.run ρ) ∧
    Holds (bs.foldl Step.run ρ) (bs.foldl Context.next c).facts := by
  induction bs generalizing c ρ j with
  | nil => exact ⟨⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,facts⟩
  | cons b bs ih =>
    simp only [ordered,Bool.and_eq_true,List.all_eq_true] at order
    obtain ⟨⟨scope,fresh⟩,rest⟩ := order
    obtain ⟨now,later⟩ := valid_append.mp checked
    have keep := Step.preserves (ρ := ρ) fresh
    have next : Holds (b.run ρ) (c.next b).facts := by
      apply holds_append.mpr
      exact ⟨fun e h => (scoped_eval keep (scope e h) 0).mp (facts e h),
        Step.established fresh facts now⟩
    obtain ⟨same,done⟩ := ih rest next later
    refine ⟨⟨keep.1.trans same.1,keep.2.1.trans same.2.1,keep.2.2.1.trans same.2.2.1,
      keep.2.2.2.1.trans same.2.2.2.1,?_⟩,done⟩
    intro i hi
    exact (keep.2.2.2.2 i hi).trans (same.2.2.2.2 i (by simp [Context.next]; omega))

end Makoto.S1.ArrayCall
