import HostTypedSymbolicBasis

/-! Give each original integer binder a coordinate. Extract lower
    bounds only from facts of the current obligation and their
    positive conjuncts, not from carrier membership alone. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def numericType : Ty → Bool
  | .Int _ | .MathInt => true
  | _ => false

def binder (x : Name) : List Var → Option Form
  | [] => none
  | v::vs => if x = v.name then
      if numericType v.ty then some ⟨0,[1]⟩ else none
    else (binder x vs).map shift

def coordinatesOf (ρ : Valuation) (vs : List Var) := vs.map fun v => (ρ v.name).num

def contains (q : Term) : Term → Bool
  | t@(.bin .and a b) => decide (t = q) || contains q a || contains q b
  | t => decide (t = q)

def known (hs : List Term) (q : Term) := hs.any (contains q)

def nonnegative (hs : List Term) (t : Term) : Bool :=
  known hs (.bin .le (.int 0) t) || known hs (.bin .ge t (.int 0)) ||
    match t with
    | .int n => decide (0 ≤ n)
    | .bin .add a b => nonnegative hs a && nonnegative hs b
    | .bin .mul a b => nonnegative hs a && nonnegative hs b
    | _ => false

variable {p : Schema.Program} {ρ : Valuation} {vs : List Var} {x : Name} {f : Form}
    {ty : Ty} {z : Image}

theorem shape (fit : Fit p false ty z) (num : numericType ty = true) :
    z = .int z.num := by
  cases fit <;> first | rfl | contradiction

theorem bound (well : ∀ v ∈ vs, Fit p false v.ty (ρ v.name))
    (ok : binder x vs = some f) : ρ x = .int (Form.run (coordinatesOf ρ vs) f) := by
  induction vs generalizing f with
  | nil => contradiction
  | cons v vs ih =>
    rw [binder] at ok
    split at ok
    · rename_i eq
      split at ok <;> try contradiction
      rename_i pass
      cases ok
      rw [eq]
      simp only [coordinatesOf,List.map_cons,Form.run]
      simp [Form.dot]
      exact shape (well v List.mem_cons_self) pass
    obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [coordinatesOf,List.map_cons,shifted]
    exact ih (fun _ mem => well _ (List.mem_cons_of_mem _ mem)) hit

variable [Meaning] {hs : List Term} {q t : Term}

theorem contained (holds : t.holds p ρ) (ok : contains q t = true) : q.holds p ρ := by
  fun_induction contains q t
  case case1 a b l r =>
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · rcases Bool.or_eq_true_iff.mp h with eq | left
      · rwa [← of_decide_eq_true eq]
      exact l holds.1 left
    exact r holds.2 h
  case case2 =>
    rwa [← of_decide_eq_true ok]

theorem learned (facts : ∀ h ∈ hs, h.holds p ρ) (ok : known hs t = true) : t.holds p ρ := by
  obtain ⟨h,mem,contains⟩ := List.any_eq_true.mp ok
  exact contained (facts h mem) contains

theorem lower (facts : ∀ h ∈ hs, h.holds p ρ) (ok : nonnegative hs t = true) :
    0 ≤ (t.val p ρ).num := by
  induction t <;> rw [nonnegative.eq_def] at ok <;>
    rcases Bool.or_eq_true_iff.mp ok with known | step
  all_goals try
    rcases Bool.or_eq_true_iff.mp known with le | ge
    · exact learned facts le
    exact learned facts ge
  all_goals try contradiction
  case int => exact of_decide_eq_true step
  case bin op a b ih jh =>
    cases op <;> try contradiction
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp step
      exact Int.add_nonneg (ih l) (jh r)
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp step
    exact Int.mul_nonneg (ih l) (jh r)

#print axioms bound
#print axioms contained
#print axioms lower
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
