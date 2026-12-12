import Makoto.Prelude

/-! Local soundness of `linear4/sequences.rs`. One observation is applied
uniformly to all elements and lists in a valuation. Only scalar predicates
are retained as hypotheses. The Rust traversal must check the carrier,
binder identities, operations and polarity of the original goal. -/

namespace NativeProof.RecordSequences
open Makoto.Seq

variable {α : Type}

theorem mapLen (f : α → Int) (xs : List α) : len (xs.map f) = len xs := by
  unfold len
  rw [List.length_map]

/-- The clipped half-open subrange commutes even for invalid endpoints. -/
theorem mapSubrange (f : α → Int) (xs : List α) (a b : Int) :
    subrange (xs.map f) a b = (subrange xs a b).map f := by
  unfold subrange
  rw [List.map_take, List.map_drop]

theorem mapConcat (f : α → Int) (xs ys : List α) :
    concat (xs.map f) (ys.map f) = (concat xs ys).map f := by
  unfold concat
  rw [List.map_append]

theorem mapUpdate (f : α → Int) (xs : List α) (i : Int) (x : α) :
    update (xs.map f) i (f x) = (update xs i x).map f := by
  unfold update
  split
  · exact List.map_set.symm
  · rfl

variable [Inhabited α]

/-- Negative indices and failed natural-number lookups both use the
carrier default. The integer carrier's default is zero. -/
theorem mapGet (f : α → Int) (hf : f default = 0) (xs : List α) (i : Int) :
    get (xs.map f) i = f (get xs i) := by
  have hd : f default = (default : Int) := hf
  unfold Makoto.Seq.get
  split
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      ← hd, Option.getD_map]
  · exact hd.symm

/-- Pick a non-default member of the unequal pair and mark just that
element. The observation may identify any number of other elements. -/
theorem separate (x y : α) (hne : x ≠ y) :
    ∃ f : α → Int, f default = 0 ∧ f x ≠ f y := by
  classical
  by_cases hx : x = default
  · subst x
    exact ⟨fun z => if z = y then 1 else 0, if_neg hne, by simp [hne]⟩
  · exact ⟨fun z => if z = x then 1 else 0, if_neg (Ne.symm hx), by simp [Ne.symm hne]⟩

theorem elementEq (x y : α) (h : ∀ f : α → Int, f default = 0 → f x = f y) :
    x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨f, hf, diff⟩ := separate x y ne
  exact diff (h f hf)

theorem listEq (xs ys : List α)
    (h : ∀ f : α → Int, f default = 0 → xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases h (fun _ => 0) rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h (fun _ => 0) rfl
    | cons y ys =>
      have parts (f : α → Int) (hf : f default = 0) :
          f x = f y ∧ xs.map f = ys.map f := List.cons.inj (h f hf)
      rw [elementEq x y (fun f hf => (parts f hf).1), ih ys (fun f hf => (parts f hf).2)]

/- Typed structural fragment. The index operations and comparisons may be
arbitrary functions on integers, covering the accepted arithmetic and all
six comparisons. There is no conversion from an element to an index. -/
inductive Kind where
  | index | element | seq | predicate

def Value (α : Type) : Kind → Type
  | .index => Int
  | .element => α
  | .seq => List α
  | .predicate => Prop

structure Env (α : Type) where
  index : Nat → Int
  element : Nat → α
  seq : Nat → List α

def Env.observe (ρ : Env α) (f : α → Int) : Env Int :=
  ⟨ρ.index, fun i => f (ρ.element i), fun i => (ρ.seq i).map f⟩

def image (f : α → Int) : (k : Kind) → Value α k → Value Int k
  | .index, n => n
  | .element, x => f x
  | .seq, xs => xs.map f
  | .predicate, p => p

inductive Expr : Kind → Type where
  | index (i : Nat) : Expr .index
  | element (i : Nat) : Expr .element
  | seq (i : Nat) : Expr .seq
  | lit (n : Int) : Expr .index
  | arith (op : Int → Int → Int) (a b : Expr .index) : Expr .index
  | compare (op : Int → Int → Prop) (a b : Expr .index) : Expr .predicate
  | conj (a b : Expr .predicate) : Expr .predicate
  | neg (p : Expr .predicate) : Expr .predicate
  | length (s : Expr .seq) : Expr .index
  | read (s : Expr .seq) (i : Expr .index) : Expr .element
  | slice (s : Expr .seq) (a b : Expr .index) : Expr .seq
  | write (s : Expr .seq) (i : Expr .index) (v : Expr .element) : Expr .seq

def eval (ρ : Env α) : {k : Kind} → Expr k → Value α k
  | _, .index i => ρ.index i
  | _, .element i => ρ.element i
  | _, .seq i => ρ.seq i
  | _, .lit n => n
  | _, .arith op a b => op (eval ρ a) (eval ρ b)
  | _, .compare op a b => op (eval ρ a) (eval ρ b)
  | _, .conj a b => eval ρ a ∧ eval ρ b
  | _, .neg p => ¬ eval ρ p
  | _, .length s => len (eval ρ s)
  | _, .read s i => Makoto.Seq.get (α := α) (eval ρ s) (eval ρ i)
  | _, .slice s a b => subrange (eval ρ s) (eval ρ a) (eval ρ b)
  | _, .write s i v => update (eval ρ s) (eval ρ i) (eval ρ v)

theorem evalObserve (ρ : Env α) (f : α → Int) (hf : f default = 0)
    {k : Kind} (t : Expr k) : eval (ρ.observe f) t = image f k (eval ρ t) := by
  induction t <;> simp_all only [eval, image, Env.observe, mapLen, mapSubrange,
    mapUpdate, mapGet f hf]

/-- Element and list equality occur only as positive conclusions. -/
inductive Claim where
  | scalar (p : Expr .predicate)
  | sameElement (a b : Expr .element)
  | sameList (a b : Expr .seq)

def holds (ρ : Env α) : Claim → Prop
  | .scalar p => eval ρ p
  | .sameElement a b => eval ρ a = eval ρ b
  | .sameList a b => eval ρ a = eval ρ b

/-- Apply the checked integer goal once per observation. Omitted source
hypotheses need no interpretation in the integer valuation. -/
theorem transport (premises : List (Expr .predicate)) (claim : Claim)
    (checked : ∀ σ : Env Int, (∀ p ∈ premises, eval σ p) → holds σ claim)
    (ρ : Env α) (facts : ∀ p ∈ premises, eval ρ p) : holds ρ claim := by
  have observed (f : α → Int) (hf : f default = 0) : holds (ρ.observe f) claim := by
    apply checked
    intro p hp
    rw [evalObserve ρ f hf p]
    exact facts p hp
  cases claim with
  | scalar p =>
    have h := observed (fun _ => 0) rfl
    rw [holds, evalObserve ρ _ rfl p] at h
    exact h
  | sameElement a b =>
    apply elementEq (α := α) (eval ρ a) (eval ρ b)
    intro f hf
    have h := observed f hf
    rw [holds, evalObserve ρ f hf a, evalObserve ρ f hf b] at h
    exact h
  | sameList a b =>
    apply listEq (α := α) (eval ρ a) (eval ρ b)
    intro f hf
    have h := observed f hf
    rw [holds, evalObserve ρ f hf a, evalObserve ρ f hf b] at h
    exact h

end NativeProof.RecordSequences
