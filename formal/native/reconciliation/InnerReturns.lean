import Init

namespace NiuePay.InnerReturns
set_option autoImplicit false

/-- Projected pending-exception transitions along any finite path.
    A foreign step includes deallocation and all non-generated runtime calls. -/
structure Body where
  touches : Bool
  edges : List Nat

def valid (n : Nat) (b : Body) : Bool :=
  !b.touches && b.edges.all (· < n)

inductive Run (code : List Body) (runtime : Bool → Bool → Prop) :
    Nat → Bool → Bool → Prop where
  | empty (i a) : Run code runtime i a a
  | foreign {i a b c} : runtime a b → Run code runtime i b c → Run code runtime i a c
  | setFlag {i a b c row} : code[i]? = some row → row.touches = true →
      Run code runtime i b c → Run code runtime i a c
  | invoke {i j a b c row} : code[i]? = some row → j ∈ row.edges →
      Run code runtime j a b → Run code runtime i b c → Run code runtime i a c
  | unknown {i a b} : code.length ≤ i → Run code runtime i a b

theorem preserved {code : List Body} {runtime : Bool → Bool → Prop}
    (externalSafe : ∀ a b, runtime a b → b = a)
    (ok : code.all (valid code.length) = true)
    {i : Nat} {a b : Bool} (run : Run code runtime i a b) (known : i < code.length) : b = a := by
  induction run with
  | empty => rfl
  | foreign step _ ih => exact (ih known).trans (externalSafe _ _ step)
  | setFlag get flag _ _ =>
    have h := List.all_eq_true.mp ok _ (List.mem_of_getElem? get)
    simp [valid, flag] at h
  | invoke get edge _ _ inside next =>
    have h := List.all_eq_true.mp ok _ (List.mem_of_getElem? get)
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact (next known).trans (inside (h.2 _ edge))
  | unknown h => exact absurd known (Nat.not_lt.mpr h)

inductive Op where
  | skip | join | copy | drop
  deriving DecidableEq

/-- Unit copies and forward jumps leave the observable state unchanged.
    The runtime contract covers each destructor in order. -/
def tail {σ : Type} (drop : σ → σ) : List Op → σ → σ
  | [], s => s
  | .drop :: t, s => tail drop t (drop s)
  | _ :: t, s => tail drop t s

theorem cleanup {σ : Type} (observable : σ → σ) (safe : ∀ s, observable s = s)
    (t : List Op) (s : σ) : tail observable t s = s := by
  induction t with
  | nil => rfl
  | cons a _ ih => cases a <;> simp [tail, safe, ih]

structure Exit where
  normal : List Op
  -- A check has priority. Otherwise use a closed body in the footprint.
  mode : List Op ⊕ Nat

def linked (n : Nat) (x : Exit) : Bool :=
  match x.mode with
  | .inl _ => true
  | .inr i => decide (i < n)

def resume {σ : Type} (drop : σ → σ) (x : Exit) (pending : Bool) (s : σ) : Bool × σ :=
  match x.mode, pending with
  | .inl out, true => (true, tail drop out s)
  | _, _ => (false, tail drop x.normal s)

theorem transfer {σ : Type} {code : List Body} {runtime : Bool → Bool → Prop}
    (externalSafe : ∀ a b, runtime a b → b = a)
    (ok : code.all (valid code.length) = true)
    (drop : σ → σ) (safe : ∀ s, drop s = s)
    (x : Exit) (bounded : linked code.length x = true)
    (pending : Bool) (s : σ)
    (runs : ∀ i, x.mode = .inr i → Run code runtime i false pending) :
    resume drop x pending s = (pending, s) := by
  cases h : x.mode with
  | inl t => cases pending <;> simp [resume, h, cleanup drop safe]
  | inr i =>
    simp [linked, h] at bounded
    rw [preserved externalSafe ok (runs i h) bounded]
    simp [resume, h, cleanup drop safe]

#print axioms preserved
#print axioms cleanup
#print axioms transfer

end NiuePay.InnerReturns
