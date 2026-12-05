import audit.NativeProof.Prelude

/-! Observation algebra for the verifier's recursive interval matcher. Scalar
arguments, operators and applications are arbitrary pure functions. List
observations are confined to the constructors below. A dependent conditional
whose proof binder occurs in a branch is rejected by the Rust matcher. -/
namespace NativeProof.FrameFootprint

open Makoto.Seq

def Domain (s : List Int) (lo hi : Int) : Prop :=
  ∀ j, 0 ≤ j → j < len s → lo ≤ get s j ∧ get s j ≤ hi

/-- Finite read discovery records each observed integer index and every
whole-list range predicate. Looking up an out-of-range index keeps the
pinned prelude's default semantics. -/
inductive Finite (indices : List Int) (ranges : List (Int × Int)) :
    {α : Type} → (List Int → α) → Prop where
  | scalar (v : α) : Finite indices ranges (fun _ => v)
  | length : Finite indices ranges len
  | cell (i : Int) (seen : i ∈ indices) : Finite indices ranges (fun s => get s i)
  | range (lo hi : Int) (seen : (lo,hi) ∈ ranges) : Finite indices ranges (fun s => Domain s lo hi)
  | app {x : List Int → α} (f : α → β) (hx : Finite indices ranges x) :
      Finite indices ranges (fun s => f (x s))
  | pair {x : List Int → α} {y : List Int → β} (f : α → β → γ)
      (hx : Finite indices ranges x) (hy : Finite indices ranges y) :
      Finite indices ranges (fun s => f (x s) (y s))
  | select {c : List Int → Bool} {x y : List Int → α} (hc : Finite indices ranges c)
      (hx : Finite indices ranges x) (hy : Finite indices ranges y) :
      Finite indices ranges (fun s => if c s then x s else y s)
  | bounded (lo hi : Int) (p : Int → List Int → Prop)
      (each : ∀ i, lo ≤ i → i < hi → Finite indices ranges (p i)) :
      Finite indices ranges (fun s => ∀ i, lo ≤ i → i < hi → p i s)

theorem Finite.sound {indices : List Int} {ranges : List (Int × Int)} {α} {f : List Int → α}
    (trace : Finite indices ranges f) (s t : List Int) (lengths : len s = len t)
    (reads : ∀ i ∈ indices, get s i = get t i)
    (domains : ∀ r ∈ ranges, Domain s r.1 r.2 ∧ Domain t r.1 r.2) : f s = f t := by
  induction trace with
  | scalar => rfl
  | length => exact lengths
  | cell i h => exact reads i h
  | range lo hi h =>
    obtain ⟨l,r⟩ := domains (lo,hi) h
    exact propext ⟨fun _ => r, fun _ => l⟩
  | app _ _ ih => exact congrArg _ ih
  | pair f _ _ ix iy => dsimp; rw [ix,iy]
  | select _ _ _ ic ix iy => dsimp; rw [ic,ix,iy]
  | bounded lo hi p _ ih =>
    apply propext
    constructor <;> intro h i low high
    · exact Eq.mp (ih i low high) (h i low high)
    · exact Eq.mpr (ih i low high) (h i low high)

inductive Expr : Type → Type 1 where
  | scalar {α} (f : Int → Int → α) : Expr α
  | length : Expr Int
  | range (lo hi : Int) : Expr Prop
  | last : Expr Int
  | previous : Expr Int
  | apply {α β} (f : α → β) (x : Expr α) : Expr β
  | pair {α β γ} (f : α → β → γ) (x : Expr α) (y : Expr β) : Expr γ
  | select {α} (test : Expr Prop) (yes no : Expr α) : Expr α
  | atStart {α} (yes no : Expr α) : Expr α

noncomputable def Expr.eval {α} (s : List Int) (a b previous : Int) : Expr α → α
  | .scalar f => f a b
  | .length => len s
  | .range lo hi => Domain s lo hi
  | .last => get s (b-1)
  | .previous => previous
  | .apply f x => f (x.eval s a b previous)
  | .pair f x y => f (x.eval s a b previous) (y.eval s a b previous)
  | .select c yes no => @ite _ (c.eval s a b previous) (Classical.propDecidable _)
      (yes.eval s a b previous) (no.eval s a b previous)
  | .atStart yes no => if b = a then yes.eval s a b previous else no.eval s a b previous

/-- A range atom can stand only for one of the complete declared domains.
At the original call, a read or recursive call is legal only in the branch
that proves the end differs from the start. -/
def Expr.Allowed {α} (ranges : List (Int × Int)) (step : Bool) : Expr α → Prop
  | .scalar _ | .length => True
  | .range lo hi => (lo, hi) ∈ ranges
  | .last | .previous => step = true
  | .apply _ x => x.Allowed ranges step
  | .pair _ x y => x.Allowed ranges step ∧ y.Allowed ranges step
  | .select c x y => c.Allowed ranges step ∧ x.Allowed ranges step ∧ y.Allowed ranges step
  | .atStart x y => x.Allowed ranges false ∧ y.Allowed ranges true

theorem local_agreement {α} (x : Expr α) (left right : List Int) (a b p q : Int)
    (ranges : List (Int × Int)) (lengths : len left = len right)
    (domains : ∀ r ∈ ranges, Domain left r.1 r.2 ∧ Domain right r.1 r.2)
    (edge : b ≠ a → get left (b-1) = get right (b-1) ∧ p = q)
    (step : Bool) (active : step = true → b ≠ a) (ok : x.Allowed ranges step) :
    x.eval left a b p = x.eval right a b q := by
  induction x generalizing step with
  | scalar f => rfl
  | length => exact lengths
  | range lo hi =>
    obtain ⟨l,r⟩ := domains (lo,hi) ok
    exact propext ⟨fun _ => r, fun _ => l⟩
  | last => exact (edge (active ok)).1
  | previous => exact (edge (active ok)).2
  | apply f x ih => exact congrArg f (ih step active ok)
  | pair f x y ix iy =>
    obtain ⟨hx,hy⟩ := ok
    simp only [Expr.eval, ix step active hx, iy step active hy]
  | select c x y ic ix iy =>
    obtain ⟨hc,hx,hy⟩ := ok
    by_cases h : c.eval left a b p
    · have h' := Eq.mp (ic step active hc) h
      simp only [Expr.eval, if_pos h, if_pos h', ix step active hx]
    · have h' : ¬ c.eval right a b q := fun v => h (Eq.mpr (ic step active hc) v)
      simp only [Expr.eval, if_neg h, if_neg h', iy step active hy]
  | atStart x y ix iy =>
    obtain ⟨hx,hy⟩ := ok
    by_cases h : b = a
    · simp only [Expr.eval, if_pos h]
      exact ix false (by simp) hx
    · simp only [Expr.eval, if_neg h]
      exact iy true (fun _ => h) hy

/-- The general same-position case can depend on the absolute start, end,
input length, a seed, global range tests and nested pure expressions. The
source equation is needed only on the two input lists, inside their bounds. -/
theorem same_interval (fold : List Int → Int → Int → Int) (body : Expr Int)
    (left right : List Int) (a : Int) (n : Nat) (ranges : List (Int × Int))
    (ok : body.Allowed ranges false) (lengths : len left = len right)
    (domains : ∀ r ∈ ranges, Domain left r.1 r.2 ∧ Domain right r.1 r.2)
    (equation : ∀ s ∈ [left,right], ∀ b, a ≤ b → b ≤ len s →
      fold s a b = body.eval s a b (fold s a (b-1)))
    (bound : a+n ≤ len left)
    (agree : ∀ j, a ≤ j → j < a+n → get left j = get right j) :
    fold left a (a+n) = fold right a (a+n) := by
  induction n with
  | zero =>
    change a+0 ≤ len left at bound
    change fold left a (a+0) = fold right a (a+0)
    simp only [Int.add_zero] at bound ⊢
    rw [equation left (by simp) a (by omega) bound,
        equation right (by simp) a (by omega) (by omega)]
    exact local_agreement body left right a a _ _ ranges lengths domains
      (fun h => False.elim (h rfl)) false (by simp) ok
  | succ n ih =>
    have before : a+n ≤ len left := by omega
    have prior := ih before (fun j low high => agree j low (by omega))
    have low : a ≤ a+(n.succ : Int) := by omega
    rw [equation left (by simp) _ low bound,
        equation right (by simp) _ low (by omega)]
    apply local_agreement body left right _ _ _ _ ranges lengths domains _ false (by simp) ok
    intro _
    constructor
    · exact agree _ (by omega) (by omega)
    · simpa only [show a + (n.succ : Int) - 1 = a + n by omega] using prior

/-- A recurrence branch choice must replay its condition before its selected
body or positive source equation can replace the original call. -/
inductive Rewrite {α : Type} : α → α → Prop where
  | same (a : α) : Rewrite a a
  | equation {a b : α} (h : a = b) : Rewrite a b
  | yes (p : Prop) [Decidable p] (a b : α) (h : p) : Rewrite (if p then a else b) a
  | no (p : Prop) [Decidable p] (a b : α) (h : ¬p) : Rewrite (if p then a else b) b
  | map {a b : α} (f : α → α) (prior : Rewrite a b) : Rewrite (f a) (f b)
  | join {a b c : α} (first : Rewrite a b) (next : Rewrite b c) : Rewrite a c

theorem Rewrite.sound {α : Type} {a b : α} (e : Rewrite a b) : a = b := by
  induction e with
  | same => rfl
  | equation h => exact h
  | yes p a b h => simp [h]
  | no p a b h => simp [h]
  | map f _ ih => exact congrArg f ih
  | join _ _ ih ih' => exact ih.trans ih'

/-- Application and infix argument rewrites can cross sorts, such as an
integer comparison consumed by a Boolean-valued helper. -/
theorem Rewrite.application {α β γ : Type} {a a' : α} {b b' : β}
    (f : α → β → γ) (left : Rewrite a a') (right : Rewrite b b') :
    Rewrite (f a b) (f a' b') := .equation (by rw [left.sound, right.sound])

theorem Rewrite.integer_complement (a x : Int) : Rewrite (a - (a - x)) x :=
  .equation (by omega)

theorem wrong_guard_refused :
    ¬ Rewrite (if (3 : Int) < 2 then (4 : Int) else 8) 4 := by
  intro h
  have eq := h.sound
  omega

theorem changed_last_is_observable :
    get ([3,7] : List Int) 0 = get [3,8] 0 ∧ get ([3,7] : List Int) 1 ≠ get [3,8] 1 := by
  decide

theorem unguarded_previous_refused (rs : List (Int × Int)) :
    ¬ Expr.Allowed rs false .previous := by simp [Expr.Allowed]

end NativeProof.FrameFootprint
