import audit.NativeProof.BinderScope

namespace NativeProof.BinderScope

/-- Occurrences use one identifier type. Binder names are assigned in a
separate pass. The operator carried by a binding node can quantify over a
whole carrier, including a dependent branch or a continuation of a let. -/
inductive Expr (K V : Type)
  | ref (i : K)
  | atom (v : V)
  | one (f : V → V) (a : Expr K V)
  | two (f : V → V → V) (a b : Expr K V)
  | localBinder (id : K) (f : (V → V) → V) (body : Expr K V)

def replace {K V : Type} [DecidableEq K] (v : K → V) (k : K) (x : V) := fun i => if i = k then x else v i

def Expr.meaning {K V : Type} [DecidableEq K] (v : K → V) : Expr K V → V
  | .ref i => v i
  | .atom x => x
  | .one f a => f (a.meaning v)
  | .two f a b => f (a.meaning v) (b.meaning v)
  | .localBinder i f body => f fun x => body.meaning (replace v i x)

def Agree (s : Scope Name) (left : Nat → V) (right : Name → V) :=
  ∀ i n, byId s i = some n → left i = right n

theorem agree_open [DecidableEq Name] (s : Scope Name) (left : Nat → V) (right : Name → V)
    (agree : Agree s left right) (id : Nat) (name : Name) (fresh : name ∉ s.map Prod.snd) (x : V) :
    Agree ((id, name) :: s) (replace left id x) (replace right name x) := by
  intro i n found
  by_cases same : id = i
  · simp [byId, same] at found
    simp [replace, same, found]
  · have old : byId s i = some n := by simpa [byId, same] using found
    have different : n ≠ name := fun eq => fresh (eq ▸ found_in s i n old)
    simpa [replace, Ne.symm same, different] using agree i n old

/-- The relation requires precisely the name used by lookup and the freshness
of the active scope at each binder. Traversal order among independent siblings
may affect the spelling but has no effect on meaning. -/
inductive Rendered {Name V : Type} [DecidableEq Name] : Scope Name → Expr Nat V → Expr Name V → Prop
  | ref (found : byId s i = some n) : Rendered s (.ref i) (.ref n)
  | atom : Rendered s (.atom x) (.atom x)
  | one (body : Rendered s a a') : Rendered s (.one f a) (.one f a')
  | two (left : Rendered s a a') (right : Rendered s b b') :
      Rendered s (.two f a b) (.two f a' b')
  | localBinder (ok : choose (s.map Prod.snd) fallback fuel next wanted = some (n, after))
      (body : Rendered ((i,n) :: s) a a') :
      Rendered s (.localBinder i f a) (.localBinder n f a')

theorem rendered_meaning [DecidableEq Name] {s : Scope Name} {a : Expr Nat V} {b : Expr Name V}
    (trace : Rendered s a b) (left : Nat → V) (right : Name → V) (agree : Agree s left right) :
    a.meaning left = b.meaning right := by
  induction trace generalizing left right with
  | ref found => exact agree _ _ found
  | atom => rfl
  | one _ ih => exact congrArg _ (ih _ _ agree)
  | two _ _ ia ib => simp only [Expr.meaning, ia _ _ agree, ib _ _ agree]
  | localBinder ok _ ih =>
    simp only [Expr.meaning]
    apply congrArg _
    funext x
    exact ih _ _ (agree_open _ _ _ agree _ _ (chosen_fresh _ _ _ _ _ _ _ ok) x)

end NativeProof.BinderScope
