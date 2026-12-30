import HostTypedGuardedTerm
import HostTypedDriverSource

/-! Compute hypotheses without using any goal or other hypothesis
    as a premise. Unsupported assumptions are omitted. The claim
    itself must be proved in full, including application domains. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def learn (work : Term → Option Form) : List Term → Rows
  | [] => []
  | a::as => (rows work a).getD [] ++ learn work as

def check (p : Schema.Program) (t : Table) (n : Nat)
    (vs : List Var) (hs : List Term) (q : Term) :=
  let rs := learn (expression p t n [] vs n) hs
  (rows (expression p t n rs vs n) q).any (implies rs)

def prove (p : Schema.Program) (t : Table) (n : Nat)
    (vs : List Var) (hs : List Term) (q : Term) :=
  check p t n vs hs q || Driver.prove p n hs q

variable [M : Meaning] {p : Schema.Program} {t : Table} {n : Nat}
    {ρ : Valuation} {vs : List Var} {xs : List Int} {work : Term → Option Form}
    {q : Term} {hs : List Term} {g : Obligation}

theorem learned (data : Exact p M ρ xs work) (facts : ∀ h ∈ hs, h.holds p ρ) :
    Holds xs (learn work hs) := by
  induction hs with
  | nil => exact empty
  | cons a rest ih =>
    rw [learn,append]
    refine ⟨?_,ih (fun h mem => facts _ (List.mem_cons_of_mem _ mem))⟩
    cases hit : rows work a with
    | none => exact empty
    | some rs => exact (exactRows data hit).mp (facts a List.mem_cons_self)

theorem checked (all : ∀ c, Law p t M c) (well : ∀ v ∈ vs, Fit p false v.ty (ρ v.name))
    (facts : ∀ h ∈ hs, h.holds p ρ) (ok : check p t n vs hs q = true) : q.holds p ρ := by
  have current := learned (exactValues all well empty n n) facts
  obtain ⟨ts,hit,pass⟩ := (Option.any_eq_true ..).mp ok
  exact (exactRows (exactValues all well current n n) hit).mpr (implied current pass)

theorem proved (eqs : Follows p M) (all : ∀ c, Law p t M c)
    (well : ∀ v ∈ vs, Fit p false v.ty (ρ v.name)) (facts : ∀ h ∈ hs, h.holds p ρ)
    (ok : prove p t n vs hs q = true) : q.holds p ρ := by
  rcases Bool.or_eq_true_iff.mp ok with symbolic | plain
  · exact checked all well facts symbolic
  exact Driver.proved eqs facts plain

theorem valid (eqs : Follows p M) (all : ∀ c, Law p t M c)
    (ok : prove p t n g.binders g.hyps g.claim = true) : g.Valid p :=
  fun _ well facts => proved eqs all well facts ok

#print axioms learned
#print axioms checked
#print axioms proved
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
