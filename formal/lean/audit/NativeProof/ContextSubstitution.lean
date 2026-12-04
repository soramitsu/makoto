import audit.NativeProof.Prelude
import audit.NativeProof.ContextSource

/-! Environments range over arbitrary source values. Unary and binary application
also express operator arguments and list constructors. Binding an identifier
covers quantification over every value at its carrier; a scope the simplifier
does not visit is represented by its original meaning. -/
namespace NativeProof.ContextSubstitution

abbrev Env (α : Type) := Nat → α
abbrev Outer := Nat → Bool

def bind (v : Env α) (key : Nat) (x : α) : Env α := fun i => if i = key then x else v i

inductive Expr (α : Type)
  | var (id : Nat)
  | const (value : α)
  | one (op : α → α) (x : Expr α)
  | two (op : α → α → α) (x y : Expr α)
  | binder (id : Nat) (op : (α → α) → α) (body : Expr α)
  | keep (meaning : Env α → α)

def eval (v : Env α) : Expr α → α
  | .var k => v k
  | .const c => c
  | .one op a => op (eval v a)
  | .two op a b => op (eval v a) (eval v b)
  | .binder k op body => op (fun x => eval (bind v k x) body)
  | .keep meaning => meaning v

/-- The candidate size walk accepts only a binder-free expression of outer variables. -/
def copyable (outer : Outer) : Expr α → Bool
  | .var k => outer k
  | .const _ => true
  | .one _ a => copyable outer a
  | .two _ a b => copyable outer a && copyable outer b
  | .binder .. | .keep .. => false

theorem copyable_ext (outer : Outer) (e : Expr α) (ok : copyable outer e = true)
    (v w : Env α) (agree : ∀ k, outer k = true → v k = w k) : eval v e = eval w e := by
  induction e with
  | var k => exact agree _ ok
  | const _ => rfl
  | one op a ih => exact congrArg op (ih ok)
  | two op a b ia ib =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp ok
    simp only [eval, ia l, ib r]
  | binder k op e ih => simp [copyable] at ok
  | keep _ => simp [copyable] at ok

abbrev Subst (α : Type) := Nat → Option (Expr α)

def Valid (outer : Outer) (σ : Subst α) (v : Env α) : Prop :=
  ∀ k e, σ k = some e → outer k = true ∧ copyable outer e = true ∧ v k = eval v e

def remember (σ : Subst α) (k : Nat) (rhs : Expr α) : Subst α :=
  fun i => if i = k then some rhs else σ i

theorem remember_valid {outer : Outer} {σ : Subst α} {v : Env α} (valid : Valid outer σ v)
    {k : Nat} {rhs : Expr α} (key : outer k = true) (safe : copyable outer rhs = true)
    (premise : v k = eval v rhs) : Valid outer (remember σ k rhs) v := by
  intro i e h
  by_cases same : i = k
  · subst i
    simp [remember] at h
    subst e
    exact ⟨key, safe, premise⟩
  · exact valid _ _ (by simpa [remember, same] using h)

theorem fresh_valid {outer : Outer} {σ : Subst α} {v : Env α} (valid : Valid outer σ v)
    (k : Nat) (fresh : outer k = false) (x : α) : Valid outer σ (bind v k x) := by
  have agrees (i : Nat) (h : outer i = true) : bind v k x i = v i := by
    have different : i ≠ k := fun eq => by simp [eq, fresh] at h
    simp [bind, different]
  intro i e hit
  obtain ⟨outerI, ok, was⟩ := valid i e hit
  exact ⟨outerI, ok, (agrees _ outerI).trans
    (was.trans (copyable_ext outer e ok _ _ (fun j hj => (agrees j hj).symm)))⟩

def rewrite (outer : Outer) (σ : Subst α) : Expr α → Expr α
  | .var i => (σ i).getD (.var i)
  | .const c => .const c
  | .one op a => .one op (rewrite outer σ a)
  | .two op a b => .two op (rewrite outer σ a) (rewrite outer σ b)
  | .binder k op body =>
    .binder k op (if visitsQuantifier (outer k) then rewrite outer σ body else body)
  | .keep meaning => .keep meaning

theorem rewrite_sound (outer : Outer) (σ : Subst α) (v : Env α) (valid : Valid outer σ v)
    (e : Expr α) : eval v (rewrite outer σ e) = eval v e := by
  induction e generalizing v with
  | var i =>
    cases hit : σ i with
    | none => simp [rewrite, hit]
    | some e => exact (by simpa [rewrite, hit, eval] using (valid _ _ hit).2.2.symm)
  | const _ => rfl
  | one op a ih => exact congrArg op (ih v valid)
  | two op a b ia ib => simp only [rewrite, eval, ia v valid, ib v valid]
  | binder k op body ih =>
    cases key : outer k with
    | true => simp [rewrite, visitsQuantifier, key, eval]
    | false =>
      simp only [rewrite, visitsQuantifier, key, Bool.not_false, ↓reduceIte, eval]
      apply congrArg op
      exact funext (fun x => ih _ (fresh_valid valid k key x))
  | keep _ => rfl

/-- The simplifier rewrites each premise using only earlier established
equalities. The claim is rewritten last. Cyclic equalities require no recursive
substitution, since a replacement is copied once. -/
inductive Premise (α : Type)
  | equal (left right : Expr α)
  | pred (p : α → Prop) (x : Expr α)
  | both (a b : Premise α)

def Premise.holds (v : Env α) : Premise α → Prop
  | .equal l r => learnedRelation (eval v l) (eval v r)
  | .pred p e => p (eval v e)
  | .both a b => splitRelation (a.holds v) (b.holds v)

def Premise.rewriteWith (outer : Outer) (σ : Subst α) : Premise α → Premise α
  | .equal l r => .equal (rewrite outer σ l) (rewrite outer σ r)
  | .pred p x => .pred p (rewrite outer σ x)
  | .both a b => .both (a.rewriteWith outer σ) (b.rewriteWith outer σ)

theorem premise_rewrite (outer : Outer) (σ : Subst α) (v : Env α) (valid : Valid outer σ v)
    (p : Premise α) : (p.rewriteWith outer σ).holds v ↔ p.holds v := by
  induction p with
  | equal l r => simp [Premise.rewriteWith, Premise.holds, rewrite_sound _ _ _ valid]
  | pred p x => simp [Premise.rewriteWith, Premise.holds, rewrite_sound _ _ _ valid]
  | both a b ia ib => simp [Premise.rewriteWith, Premise.holds, splitRelation, ia, ib]

def learnEqual (outer : Outer) (σ : Subst α) (l r : Expr α) : Subst α :=
  match l with
  | .var k =>
    if outer k && copyable outer r && (σ k).isNone then remember σ k r else σ
  | _ => σ

theorem learnEqual_valid (outer : Outer) (v : Env α) (σ : Subst α) (valid : Valid outer σ v)
    (l r : Expr α) (premise : eval v l = eval v r) : Valid outer (learnEqual outer σ l r) v := by
  cases l <;> simp only [learnEqual]
  all_goals first | exact valid | skip
  split
  next h =>
    obtain ⟨⟨key, safe⟩, _⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    exact remember_valid valid key safe premise
  · exact valid

def learn (outer : Outer) (σ : Subst α) : Premise α → Subst α
  | .equal l r => learnEqual outer σ (rewrite outer σ l) (rewrite outer σ r)
  | .pred .. => σ
  | .both a b => learn outer (learn outer σ a) b

theorem learn_sound (outer : Outer) (p : Premise α) (v : Env α) (holds : p.holds v)
    (σ : Subst α) (valid : Valid outer σ v) : Valid outer (learn outer σ p) v := by
  induction p generalizing σ with
  | equal l r =>
    apply learnEqual_valid _ _ _ valid
    simpa [rewrite_sound _ _ _ valid] using holds
  | pred _ _ => exact valid
  | both a b ia ib => exact ib holds.2 _ (ia holds.1 _ valid)

theorem goal_transfer (outer : Outer) (ps : List (Premise α)) (v : Env α) (e : Expr α)
    (premises : ∀ p ∈ ps, p.holds v) (σ : Subst α) (valid : Valid outer σ v) :
    eval v (rewrite outer (ps.foldl (learn outer) σ) e) = eval v e := by
  induction ps generalizing σ with
  | nil => exact rewrite_sound _ _ _ valid e
  | cons p ps ih =>
    exact ih (fun q h => premises q (by simp [h])) _ (learn_sound _ _ _ (premises _ (by simp)) _ valid)

/-- Simplifying a positive context keeps the rewritten premises needed to
discharge its rewritten conclusion. A conjunction is processed left to right. -/
def process (outer : Outer) (σ : Subst α) : Premise α → Subst α × List (Premise α)
  | .both a b =>
    let first := process outer σ a
    let second := process outer first.1 b
    (second.1, first.2 ++ second.2)
  | leaf => (learn outer σ leaf, [leaf.rewriteWith outer σ])

theorem process_sound (outer : Outer) (v : Env α) (p : Premise α) (hp : p.holds v)
    (σ : Subst α) (good : Valid outer σ v) :
    Valid outer (process outer σ p).1 v ∧ ∀ q ∈ (process outer σ p).2, q.holds v := by
  induction p generalizing σ with
  | equal l r | pred l r =>
    refine ⟨learn_sound _ _ _ hp _ good, ?_⟩
    intro q member
    simp only [process, List.mem_singleton] at member
    exact member ▸ (premise_rewrite _ _ _ good _).mpr hp
  | both a b ia ib =>
    obtain ⟨first, hs⟩ := ia hp.1 _ good
    obtain ⟨second, ht⟩ := ib hp.2 _ first
    refine ⟨second, fun q member => ?_⟩
    rcases List.mem_append.mp member with h | h
    · exact hs _ h
    · exact ht _ h

theorem sequent_transfer (outer : Outer) (v : Env α) (p : Premise α)
    (claim : Expr α) (truth : α → Prop)
    (proved : (∀ q ∈ (process outer (fun _ => none) p).2, q.holds v) →
      truth (eval v (rewrite outer (process outer (fun _ => none) p).1 claim))) :
    p.holds v → truth (eval v claim) := by
  intro h
  obtain ⟨valid, survivors⟩ := process_sound outer v p h (fun _ => none) (by simp [Valid])
  simpa [rewrite_sound _ _ _ valid] using proved survivors

def elementwise : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => a = b ∧ elementwise as bs
  | _, _ => False

theorem literal_equality (a b : List α) : elementwise a b ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [elementwise]
  | cons x xs ih => cases b <;> simp [elementwise, ih]

theorem literal_get (s : List Int) (i : Int) :
    Makoto.Seq.get s i = if 0 ≤ i then (s[i.toNat]?).getD 0 else 0 := by
  rfl

theorem literal_push (s : List Int) (v : Int) :
    Makoto.Seq.push s v = s ++ [v] := rfl

theorem replicate_length (n : Nat) (x : α) :
    Makoto.Seq.len (List.replicate n x) = (n : Int) := by simp [Makoto.Seq.len]


end NativeProof.ContextSubstitution
