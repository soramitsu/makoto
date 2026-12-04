import audit.NativeProof.DescentCall

/-! Congruence of an interned key uses its tag and its *ordered* children. The
construction is parametric in values and operation meanings. Opaque results
receive fresh keys, even if two occurrences have the same observed value. -/
namespace NativeProof.Descent.Symbols

structure TermKey (α : Type) where
  tag : α
  children : List Nat
  deriving DecidableEq

structure State (α β : Type) where
  values : List β
  lookup : TermKey α → Option Nat

def operands (values : List β) (keys : List Nat) := keys.mapM fun i => values[i]?

def Sound (sem : α → List β → β) (s : State α β) :=
  ∀ k i, s.lookup k = some i →
    ∃ vs, operands s.values k.children = some vs ∧ s.values[i]? = some (sem k.tag vs)

theorem operands_extend (xs tail : List β) (ks : List Nat) (vs : List β)
    (h : operands xs ks = some vs) : operands (xs ++ tail) ks = some vs := by
  induction ks generalizing vs with
  | nil => simpa [operands] using h
  | cons k ks ih =>
    cases head : xs[k]? with
    | none => simp [operands, List.mapM_cons, head] at h
    | some v =>
      have inRange := (List.getElem?_eq_some_iff.mp head).choose
      cases rest : operands xs ks with
      | none => simp [operands, List.mapM_cons, head, operands] at rest h; simp_all
      | some us =>
        have extra := ih us rest
        unfold operands at h rest extra ⊢
        simp [List.mapM_cons, head, rest] at h
        simp [List.mapM_cons, List.getElem?_append_left inRange, head, extra, h]

theorem value_extend {xs : List β} {k : Nat} {v : β} (h : xs[k]? = some v) (tail : List β) :
    (xs ++ tail)[k]? = some v := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

def State.fresh (s : State α β) (v : β) : State α β :=
  {s with values := s.values ++ [v]}

theorem fresh_sound {sem : α → List β → β} {s : State α β}
    (h : Sound sem s) (v : β) : Sound sem (s.fresh v) := by
  intro k i hit
  obtain ⟨vs, args, val⟩ := h k i hit
  exact ⟨vs, operands_extend _ [v] _ _ args, value_extend val _⟩

theorem fresh_value (s : State α β) (v : β) :
    (s.fresh v).values[s.values.length]? = some v := by simp [State.fresh]

theorem distinct_unknowns (s : State α β) (a : β) :
    s.values.length ≠ (s.fresh a).values.length := by simp [State.fresh]

def State.insert [DecidableEq α] (s : State α β) (k : TermKey α) (v : β) : State α β :=
  {s.fresh v with lookup := fun term => if term = k then some s.values.length else s.lookup term}

def intern [DecidableEq α] (s : State α β) (k : TermKey α) (v : β) : State α β × Nat :=
  match s.lookup k with
  | some old => (s, old)
  | none => (s.insert k v, s.values.length)

theorem intern_sound [DecidableEq α] (sem : α → List β → β) (s : State α β)
    (h : Sound sem s) (k : TermKey α) (vs : List β) (args : operands s.values k.children = some vs) :
    let result := intern s k (sem k.tag vs)
    Sound sem result.1 ∧ result.1.values[result.2]? = some (sem k.tag vs) := by
  dsimp only
  cases hit : s.lookup k with
  | some old =>
    obtain ⟨other, hargs, val⟩ := h k old hit
    rw [args] at hargs
    cases hargs
    simpa [intern, hit] using And.intro h val
  | none =>
    simp only [intern, hit]
    constructor
    · intro key i found
      by_cases equal : key = k
      · subst key
        simp [State.insert] at found
        subst i
        exact ⟨vs, operands_extend _ _ _ _ args, fresh_value _ _⟩
      · exact fresh_sound h _ key i (by simpa [State.insert, equal] using found)
    · exact fresh_value _ _

end NativeProof.Descent.Symbols
