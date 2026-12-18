import Entries

namespace Windows

-- A larger fuel budget may turn a refusal into a successful result, but
-- cannot change a result already established with less fuel.
def ExtendsResult {α : Type} (x y : Option α) : Prop :=
  ∀ ⦃v⦄, x = some v → y = some v

theorem ExtendsResult.refl {α : Type} (x : Option α) : ExtendsResult x x :=
  fun _ h => h

theorem ExtendsResult.none {α : Type} (x : Option α) : ExtendsResult none x :=
  fun _ h => by contradiction

theorem ExtendsResult.bind {α β : Type} {x y : Option α} {f g : α → Option β}
    (h : ExtendsResult x y) (next : ∀ a, ExtendsResult (f a) (g a)) :
    ExtendsResult (x >>= f) (y >>= g) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.mp hv
  exact Option.bind_eq_some_iff.mpr ⟨a, h ha, next a hv⟩

theorem ExtendsResult.unique {α : Type} {run : Nat → Option α}
    (stable : ∀ {m n}, m ≤ n → ExtendsResult (run m) (run n))
    {a b : α} {m n : Nat} (x : run m = some a) (y : run n = some b) : a = b := by
  rcases Nat.le_total m n with le | le
  · exact Option.some.inj ((stable le x).symm.trans y)
  · exact Option.some.inj (x.symm.trans (stable le y))

-- Track an effect only along successful executions. A failed operand,
-- a failed guard and exhaustion of the depth bound produce no result.
def OnSuccess {α : Type} (P : α → Prop) (r : Option α) : Prop :=
  ∀ ⦃a⦄, r = some a → P a

namespace OnSuccess

theorem none {α : Type} {P : α → Prop} : OnSuccess P none :=
  fun _ h => by contradiction

theorem pure {α : Type} {P : α → Prop} {a : α} (h : P a) : OnSuccess P (some a) := by
  intro b eq
  cases eq
  exact h

theorem bind {α β : Type} {P : β → Prop} {x : Option α} {f : α → Option β}
    (next : ∀ a, OnSuccess P (f a)) : OnSuccess P (x >>= f) := by
  intro b hb
  obtain ⟨a, _, ok⟩ := Option.bind_eq_some_iff.mp hb
  exact next a ok

theorem bind_of {α β : Type} {P : β → Prop} {Q : α → Prop} {x : Option α} {f : α → Option β}
    (before : OnSuccess Q x) (next : ∀ a, Q a → OnSuccess P (f a)) :
    OnSuccess P (x >>= f) := by
  intro b hb
  obtain ⟨a, ha, ok⟩ := Option.bind_eq_some_iff.mp hb
  exact next a (before ha) ok

theorem imp {α : Type} {P Q : α → Prop} {x : Option α}
    (before : OnSuccess Q x) (next : ∀ a, Q a → P a) : OnSuccess P x :=
  fun a h => next a (before h)

end OnSuccess

theorem Checks.unique {file : Option Image} {cfg : Scenario} {a b : Observation}
    (x : Checks file cfg a) (y : Checks file cfg b) : a = b := by
  obtain ⟨p, rfl, h, _⟩ := x
  obtain ⟨q, eq, k, _⟩ := y
  cases eq
  exact Windows.unique h k

end Windows
