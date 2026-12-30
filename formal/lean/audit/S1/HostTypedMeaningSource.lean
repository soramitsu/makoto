import HostTypedMeaningRanges

/-! Direct integer literals and free variables, including a copy made
    from a bounded slice. Every recovered object is independent of the
    interpretation of specification functions. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def Row (p : Schema.Program) (σ : Valuation) (w : Width) (a : Term) :=
  ∃ xs, All w xs ∧ ∀ u, @Term.val u p a σ = row xs

def Number (p : Schema.Program) (σ : Valuation) (a : Term) :=
  ∃ n, ∀ u, @Term.val u p a σ = .int n

def aliasOf (p : Schema.Program) (g : Obligation) (w : Width) (x : Term) : Term → Bool
  | .bin .eq a (.var (.free i t)) => decide (a = x) && localRow p g w i t
  | _ => false

def literal (w : Width) : (t : Term) → Option {xs : List Int // All w xs ∧
    ∀ u p σ, (@Term.val u p t σ).children = xs.map Image.int}
  | .nil => some ⟨[],by simp [All]⟩
  | .cons (.int n) tail => do
    if h : 0 ≤ n ∧ n ≤ w.top then
      let ⟨xs,hxs,same⟩ ← literal w tail
      return ⟨n::xs,by
        refine ⟨?_,by simp [same]⟩
        intro a m
        rcases List.mem_cons.mp m with rfl | mem
        · exact h
        exact hxs a mem⟩
    else none
  | _ => none

def base (p : Schema.Program) (g : Obligation) (w : Width) : Term → Bool
  | .var (.free i t) => localRow p g w i t || g.hyps.any (aliasOf p g w (var i t))
  | .node _ .list t => (literal w t).isSome
  | _ => false

def number (g : Obligation) : Term → Bool
  | .var (.free i (.Int t)) => declares g i (.Int t)
  | .var (.free i .MathInt) => declares g i .MathInt
  | .len t => Transfer.leaf t
  | .int _ => true
  | _ => false

variable {p : Schema.Program} {g : Obligation} {target : Meaning} {ρ σ : Valuation}
    {w : Width} {a : Term}

theorem basis (facts : Facts p target g ρ) (env : Stable ρ σ)
    (ok : base p g w a = true) : Row p σ w a := by
  unfold base at ok
  split at ok <;> try contradiction
  · rename_i i t
    rcases Bool.or_eq_true_iff.mp ok with direct | alias
    · obtain ⟨xs,eq,all⟩ := ranged facts direct
      exact ⟨xs,all,fun _ => (env i t).trans eq⟩
    obtain ⟨h,mem,found⟩ := List.any_eq_true.mp alias
    have e := facts.given h mem
    unfold aliasOf at found
    split at found <;> try contradiction
    obtain ⟨x,source⟩ := Bool.and_eq_true_iff.mp found
    obtain ⟨xs,eq,all⟩ := ranged facts source
    rw [of_decide_eq_true x] at e
    simp only [Term.holdsEq,Term.valVar] at e
    exact ⟨xs,all,fun _ => (env i t).trans (e.trans eq)⟩
  · obtain ⟨⟨xs,all,same⟩,_⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨xs,all,fun u => by simp [row,same]⟩

theorem index (facts : Facts p target g ρ) (env : Stable ρ σ)
    (ok : number g a = true) : Number p σ a := by
  unfold number at ok
  split at ok <;> try contradiction
  · rename_i i t
    have shape := declared facts ok
    generalize val : ρ (.free i (.Int t)) = d at shape
    cases shape
    exact ⟨_,fun _ => (env i (.Int t)).trans val⟩
  · rename_i i
    have shape := declared facts ok
    generalize val : ρ (.free i .MathInt) = d at shape
    cases shape
    exact ⟨_,fun _ => (env i .MathInt).trans val⟩
  · rename_i a
    refine ⟨(@Term.val target p a σ).children.length,?_⟩
    intro u
    have same := Erased.sameTerm (M := u) (N := target) (p := p)
      (S := fun _ => false) (fun _ bad => by contradiction) ok σ
    simp only [Term.val,Term.sem,same]
  exact ⟨_,fun _ => rfl⟩

#print axioms basis
#print axioms index
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
