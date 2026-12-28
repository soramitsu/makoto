import HostHeapContracts

/-! Expand the right side of a known variable equality inside value
    applications. The depth only limits recognition. Every substitution
    preserves the value in the original valuation. -/
namespace Makoto.S1.Raw.Full.Goal.Aliases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000

def binding (x : Name) : List Term → Term
  | [] => .var x
  | h :: rest => match h with
    | .bin .eq (.var y) t => if x = y then t else binding x rest
    | _ => binding x rest

def expand (hs : List Term) : Nat → Term → Term
  | 0,t => t
  | n+1,.var x => expand hs n (binding x hs)
  | n+1,.app i args => .app i (expand hs n args)
  | n+1,.cons x xs => .cons (expand hs n x) (expand hs n xs)
  | _+1,t => t

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}

theorem bound (ok : ∀ h ∈ hs, h.holds p ρ) (x : Name) : (binding x hs).val p ρ = ρ x := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have rest := ih (fun t mem => ok t (List.mem_cons_of_mem _ mem))
    unfold binding
    split <;> try exact rest
    split
    · rename_i same
      subst x
      exact (Term.holdsEq.mp (ok _ List.mem_cons_self)).symm
    · exact rest

theorem value (ok : ∀ h ∈ hs, h.holds p ρ) (n : Nat) (t : Term) :
    (expand hs n t).val p ρ = t.val p ρ := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t <;> first | rfl | simp only [expand,Term.valVar,Term.valApp,Term.valCons,ih,bound ok]

def same (hs : List Term) (a b : Term) : Bool :=
  decide (expand hs 16 a = expand hs 16 b)

theorem equal {a b : Term} (ok : ∀ h ∈ hs, h.holds p ρ) (eq : same hs a b = true) :
    a.val p ρ = b.val p ρ := by
  have e : expand hs 16 a = expand hs 16 b := of_decide_eq_true eq
  rw [← value ok 16 a,e,value ok]

def entails (hs : List Term) (a b : Term) : Bool :=
  same hs a b || hs.any fun h => match h with
  | .bin .eq x y => same hs a x && same hs b y
  | _ => false

theorem carried {a b : Term} (ok : ∀ h ∈ hs, h.holds p ρ) (eq : entails hs a b = true) :
    a.val p ρ = b.val p ρ := by
  simp only [entails,Bool.or_eq_true,List.any_eq_true] at eq
  rcases eq with same | ⟨h,mem,hit⟩
  · exact equal ok same
  split at hit <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hit
  rw [equal ok left,equal ok right]
  exact Term.holdsEq.mp (ok _ mem)

def wide (hs : List Term) (a : Term) : Bool :=
  hs.any fun h => match h with
  | .bin .and (.bin .le _ x) _ => decide (h = x.range .U32) && same hs a x
  | _ => false

theorem widened {a : Term} (ok : ∀ h ∈ hs, h.holds p ρ) (yes : wide hs a = true) :
    (a.range .Usize).holds p ρ := by
  obtain ⟨h,mem,hit⟩ := List.any_eq_true.mp yes
  split at hit <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨syntaxEq,eq⟩ := hit
  rw [syntaxEq] at mem
  have prior := rangeHolds.mp (ok _ mem)
  apply rangeHolds.mpr
  rw [equal ok eq]
  simp [Data.inRange,Data.bits,Data.signed] at prior ⊢
  omega

#print axioms carried
#print axioms widened
end Makoto.S1.Raw.Full.Goal.Aliases
