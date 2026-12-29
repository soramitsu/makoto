import HostWindowRows

/-! Discharge local checks from a literal assignment in the current
    path. The array rule counts actual elements, independently of
    the declared array type. -/
namespace Makoto.S1.HostLive.StaticFlow.LocalRules
open Schema Raw Full Goal
set_option autoImplicit false

def count : Term → Option Nat
  | .nil => some 0
  | .cons _ tail => (count tail).map Nat.succ
  | _ => none

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation}

theorem counted {xs : Term} {n : Nat} (eq : count xs = some n) :
    (xs.val p ρ).children.length = n := by
  fun_induction count xs generalizing n with
  | case1 => cases eq; rfl
  | case2 _ tail ih =>
    obtain ⟨k,ok,rfl⟩ := Option.map_eq_some_iff.mp eq
    simp [ih ok]
  | case3 => contradiction

def proves (claim : Term) : Term → Bool
  | .bin .eq t (.node _ .list xs) =>
    match claim with
    | .bin .lt (.int i) (.len a) => (count xs).any fun (n : Nat) => decide (a = t ∧ i < (n : Int))
    | .bin .le (.int i) (.len a) => (count xs).any fun (n : Nat) => decide (a = t ∧ i ≤ (n : Int))
    | _ => false
  | .bin .eq t (.node _ .some _) => decide (claim = (Term.isSome t).eq .yes)
  | .bin .eq t (.node _ .none _) => decide (claim = (Term.isSome t).eq .no)
  | _ => false

theorem fromLiteral {claim h : Term} (given : h.holds p ρ) (yes : proves claim h = true) :
    claim.holds p ρ := by
  unfold proves at yes
  split at yes
  · split at yes
    · simp only [Option.any_eq_true,decide_eq_true_eq] at yes
      obtain ⟨n,size,rfl,lt⟩ := yes
      rw [Term.holdsEq,Term.valNode] at given
      simpa only [Term.holdsLt,Term.valInt,Image.numInt,Term.valLen,given,
        Image.childrenNode,counted (p := p) (ρ := ρ) size] using lt
    · simp only [Option.any_eq_true,decide_eq_true_eq] at yes
      obtain ⟨n,size,rfl,le⟩ := yes
      rw [Term.holdsEq,Term.valNode] at given
      simpa only [Term.holdsLe,Term.valInt,Image.numInt,Term.valLen,given,
        Image.childrenNode,counted (p := p) (ρ := ρ) size] using le
    · contradiction
  · rw [of_decide_eq_true yes]
    rw [Term.holdsEq,Term.valNode] at given
    simp only [Term.eq,Term.holdsEq,Term.valIsSome,given]
    rfl
  · rw [of_decide_eq_true yes]
    rw [Term.holdsEq,Term.valNode] at given
    simp only [Term.eq,Term.holdsEq,Term.valIsSome,given]
    rfl
  · contradiction

def constant : Term → Bool
  | .prop true => true
  | .bin .le (.int i) (.int j) => decide (i ≤ j)
  | _ => false

theorem constantValid {t : Term} (ok : constant t = true) : t.holds p ρ := by
  unfold constant at ok
  split at ok
  · rfl
  · simpa using ok
  · contradiction

def accepts (x : WindowRows.Layout) (g : Obligation) : Bool :=
  constant g.claim || g.hyps.any (proves g.claim) || WindowRows.accepts x g

theorem valid {x : WindowRows.Layout} (ok : accepts x g = true) : g.Valid p := by
  simp only [accepts,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with (truth | ⟨h,mem,proof⟩) | window
  · intro ρ _ _
    exact constantValid truth
  · exact fun _ _ hyps => fromLiteral (hyps h mem) proof
  · exact WindowRows.valid window

#print axioms counted
#print axioms fromLiteral
#print axioms valid
end Makoto.S1.HostLive.StaticFlow.LocalRules
