import Defined

/- Typed expression rules of chapter 02 §5. Strict operators receive
their complete, evaluated argument tuple. The domain includes every
refinement and precondition, independent of the operator's default. -/
namespace Makoto.S1.Expressions
open Classical

inductive Expr (S : Type) : Type → Type 1 where
  | read {A : Type} (v : S → A) : Expr S A
  | strict {A B : Type} (arg : Expr S A) (domain : A → Prop) (f : A → B) : Expr S B
  | bind {A B : Type} (arg : Expr S A) (body : A → Expr S B) : Expr S B
  | branch {A : Type} (test : Expr S Prop) (yes no : Expr S A) : Expr S A
  | old {A : Type} (body : Expr S A) : Expr S A
  | quantify {A : Type} (every : Bool) (domain : S → A → Prop)
      (body : A → Expr S Prop) : Expr S Prop

structure Context (S : Type) where
  entry : S
  current : S

variable {S A B : Type}

/-- Logical value, including the total interpretation of every operator. -/
noncomputable def value (s : Context S) : {A : Type} → Expr S A → A
  | _, .read f => f s.current
  | _, .strict e _ f => f (value s e)
  | _, .bind e body => value s (body (value s e))
  | _, .branch c a b => if value s c then value s a else value s b
  | _, .old e => value ⟨s.entry,s.entry⟩ e
  | _, .quantify true domain body => ∀ x, domain s.current x → value s (body x)
  | _, .quantify false domain body => ∃ x, domain s.current x ∧ value s (body x)

/-- Direct successful evaluation, without consulting the generator.
Both quantifiers need an evaluation of their body at every admitted
point. Even an existential witness cannot bypass another point. -/
def eval (s : Context S) : {A : Type} → Expr S A → A → Prop
  | _, .read f, v => v = f s.current
  | _, .strict e domain f, v => ∃ x, eval s e x ∧ domain x ∧ v = f x
  | _, .bind e body, v => ∃ x, eval s e x ∧ eval s (body x) v
  | _, .branch c a b, v =>
    (eval s c True ∧ eval s a v) ∨ (eval s c False ∧ eval s b v)
  | _, .old e, v => eval ⟨s.entry,s.entry⟩ e v
  | _, .quantify every domain body, v =>
    (∀ x, domain s.current x → ∃ y, eval s (body x) y) ∧
      (v ↔ if every then ∀ x, domain s.current x → eval s (body x) True
           else ∃ x, domain s.current x ∧ eval s (body x) True)

def wd (s : Context S) : {A : Type} → Expr S A → Prop
  | _, .read _ => True
  | _, .strict e domain _ => wd s e ∧ domain (value s e)
  | _, .bind e body => wd s e ∧ wd s (body (value s e))
  | _, .branch c a b => wd s c ∧ (value s c → wd s a) ∧ (¬value s c → wd s b)
  | _, .old e => wd ⟨s.entry,s.entry⟩ e
  | _, .quantify _ domain body => ∀ x, domain s.current x → wd s (body x)

theorem exact (e : Expr S A) (s : Context S) (v : A) :
    eval s e v ↔ wd s e ∧ v = value s e := by
  induction e generalizing s with
  | read => simp [eval,wd,value]
  | strict e domain f ih => simp [eval,wd,value,ih,and_assoc]
  | bind e body arg rest => simp [eval,wd,value,arg,rest,and_assoc]
  | old e ih => exact ih _ _
  | branch c a b test yes no =>
    by_cases h : value s c <;> simp [eval,wd,value,test,yes,no,h,and_assoc]
  | quantify every domain body ih =>
    rw [eval,wd]
    simp only [ih,exists_eq_right]
    simp only [eq_iff_iff,true_iff]
    apply and_congr_right
    intro h
    have eq : ∀ x, domain s.current x → (wd s (body x) ∧ value s (body x) ↔ value s (body x)) :=
      fun x hx => and_iff_right (h x hx)
    cases every
    · simp only [Bool.false_eq_true,if_false,value]
      exact iff_congr Iff.rfl (exists_congr fun x => and_congr_right (eq x))
    · simp only [if_true,value]
      exact iff_congr Iff.rfl (forall_congr' fun x => imp_congr_right (eq x))

noncomputable def clause (e : Expr S Prop) : Defined.Clause (Context S) :=
  ⟨fun s => wd s e,fun s => value s e⟩

theorem prefix_eval {x : Context S} {prior rest : List (Defined.Clause (Context S))}
    {e : Expr S Prop} {guard : Context S → Prop}
    (all : Defined.Valid (Defined.emit guard (prior ++ clause e :: rest)))
    (entry : guard x) (earlier : Defined.Holds x prior) :
    ∃ v, eval x e v ∧ ∀ u, eval x e u → u = v := by
  have good := Defined.prefix_wd ((Defined.emit_iff _ _).mp all x entry) earlier
  exact ⟨value x e,(exact e x _).mpr ⟨good,rfl⟩,fun v h => ((exact e x v).mp h).2⟩

-- Strict pairs also serve comparison chains and argument lists. Binding
-- both endpoints outside the quantifier checks even an empty interval.
def pair (a : Expr S A) (b : Expr S B) : Expr S (A × B) :=
  .bind a fun x => .bind b fun y => .read fun _ => (x,y)

def bounded (every : Bool) (lo hi : Expr S Int) (body : Int → Expr S Prop) : Expr S Prop :=
  .bind (pair lo hi) fun ends => .quantify every (fun _ i => ends.1 ≤ i ∧ i < ends.2) body

def implies (a b : Expr S Prop) : Expr S Prop :=
  .branch a b (.read fun _ => True)

def divide (a b : Expr S Int) : Expr S Int :=
  .strict (pair a b) (fun args => args.2 ≠ 0) (fun args => args.1 / args.2)

def positive (e : Expr S Int) : Expr S Prop := .strict e (fun _ => True) (0 < ·)

private def literal (n : Int) : Expr Int Int := .read fun _ => n
private def inv (i : Int) := positive (divide (literal 1) (literal i))

example : wd ⟨1,0⟩ (.old (divide (literal 1) (.read id))) := by
  simp [wd,value,divide,pair,literal]
example : ¬wd ⟨1,0⟩ (divide (literal 1) (.read id)) := by
  simp [wd,value,divide,pair]
example : wd ⟨0,0⟩ (implies (.read fun _ => False) (inv 0)) := by
  simp [wd,value,implies]
example : ¬wd ⟨0,0⟩ (pair (.read fun _ => False) (inv 0)) := by
  simp [wd,value,pair,inv,positive,divide,literal]
example : ¬wd ⟨0,0⟩ (bounded true (divide (literal 0) (literal 0)) (literal 0) inv) := by
  simp [wd,value,bounded,pair,divide,literal]

theorem existential_control :
    value ⟨0,0⟩ (bounded false (literal 0) (literal 2) inv) ∧
    ¬wd ⟨0,0⟩ (bounded false (literal 0) (literal 2) inv) := by
  constructor
  · exact ⟨(1 : Int),by decide,show (0 : Int) < 1 / 1 by decide⟩
  · intro h
    have bad : wd ⟨0,0⟩ (inv 0) := h.2 0 (by decide)
    exact bad.1.2 rfl

end Makoto.S1.Expressions
