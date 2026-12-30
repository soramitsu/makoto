import HostTypedSymbolicTerm
import HostTypedDriverSource

/-! Check numeric equalities of recursive applications, lower
    bounds and conjunctions. The existing proof search remains an
    independent way to prove a goal, including its descent rows. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def sameValue (work : Term → Option Form) (a b : Term) :=
  (work a).any fun x => (work b).any fun y => Form.equal x y

def prove (p : Schema.Program) (t : Table) (n : Nat) (vs : List Var) (hs : List Term) :
    Term → Bool
  | .bin .and a b => prove p t n vs hs a && prove p t n vs hs b
  | .bin .eq a b => sameValue (expression p t vs hs n) a b
  | .bin .le (.int 0) a => nonnegative hs a
  | q => known hs q

def accepts (p : Schema.Program) (t : Table) (n : Nat) (g : Obligation) :=
  Driver.prove p n g.hyps g.claim || prove p t n g.binders g.hyps g.claim

variable [M : Meaning] {p : Schema.Program} {t : Table} {xs : List Int}
    {n : Nat} {work : Term → Option Form} {ρ : Valuation} {vs : List Var}
    {hs : List Term} {a b q : Term} {g : Obligation}

theorem equal (ih : Exact p M ρ xs work) (ok : sameValue work a b = true) :
    a.val p ρ = b.val p ρ := by
  obtain ⟨x,hx,rest⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨y,hy,same⟩ := (Option.any_eq_true ..).mp rest
  rw [ih hx,ih hy,Form.same same]

theorem proved (all : ∀ c, Law p t M c) (well : ∀ v ∈ vs, Fit p false v.ty (ρ v.name))
    (facts : ∀ h ∈ hs, h.holds p ρ) (ok : prove p t n vs hs q = true) : q.holds p ρ := by
  fun_induction prove p t n vs hs q
  case case1 a b ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨ih l,jh r⟩
  case case2 => exact equal (exactValues all well facts n) ok
  case case3 => exact lower facts ok
  case case4 => exact learned facts ok

theorem valid (eqs : Follows p M) (all : ∀ c, Law p t M c) (ok : accepts p t n g = true) :
    g.Valid p := by
  intro ρ well facts
  rcases Bool.or_eq_true_iff.mp ok with direct | symbolic
  · exact Driver.proved eqs facts direct
  exact proved all well facts symbolic

#print axioms equal
#print axioms proved
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
