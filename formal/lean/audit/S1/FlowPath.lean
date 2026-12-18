import FlowGen
import FlowExec

namespace Makoto.S1.Bridge
variable {bs : List (String × Carrier)} {ρ σ : Env} {n k : Nat}

theorem FitsAt.stable (ok : FitsAt ρ n bs)
    (same : ∀ i, n ≤ i → i < n + bs.length → ρ i = σ i) : FitsAt σ n bs := by
  induction bs generalizing n with
  | nil => trivial
  | cons b bs ih =>
    have step : ∀ i, n+1 ≤ i → i < n+1 + bs.length → ρ i = σ i :=
      fun i lo hi => same i (by omega) (by simp; omega)
    rcases b with ⟨name,_|_⟩
    · exact ih ok step
    · exact ⟨same n (by omega) (by simp) ▸ ok.1,ih ok.2 step⟩

theorem Fits.stable (ok : Fits bs ρ)
    (same : ∀ i, i < bs.length → ρ i = σ i) : Fits bs σ :=
  FitsAt.stable ok (fun i _ hi => same i (by simpa using hi))

theorem FitsAt.append {cs : List (String × Carrier)} (ok : FitsAt ρ n bs)
    (more : FitsAt ρ (n + bs.length) cs) : FitsAt ρ n (bs ++ cs) := by
  induction bs generalizing n with
  | nil => simpa using more
  | cons b bs ih =>
    have next : FitsAt ρ (n+1 + bs.length) cs := by
      rw [show n+1 + bs.length = n + (b :: bs).length by simp; omega]
      exact more
    rcases b with ⟨name,_|_⟩
    · exact ih ok next
    · exact ⟨ok.1,ih ok.2 next⟩

theorem Fits.appendInt (ok : Fits bs ρ) (name : String) : Fits (bs ++ [(name,.int)]) ρ :=
  FitsAt.append ok (by simp [FitsAt])

namespace Emit

def Typed (f : Proc) (s : State) :=
  ∀ i v, s i = some v → ∃ b, kind f i = some b ∧ fits b v

def Realizes (p : Path) (s : State) (ρ : Env) :=
  Fits p.decls ρ ∧ Holds p.facts ρ ∧ ∀ i t, p.vars i = some t → s i = some (t.val ρ)

def Within (n : Nat) : Term → Prop
  | .var i => i < n
  | .int _ | .bool _ | .truth _ => True
  | .add a b | .sub a b | .mul a b | .eq a b | .ne a b | .lt a b | .le a b
  | .gt a b | .ge a b | .and a b | .or a b | .imp a b | .iff a b => Within n a ∧ Within n b
  | .not a | .bnot a | .neg a | .decide a => Within n a
  | .ite a b c => Within n a ∧ Within n b ∧ Within n c

def Scoped (p : Path) :=
  (∀ t ∈ p.facts, Within p.decls.length t) ∧ ∀ i t, p.vars i = some t → Within p.decls.length t

variable {t : Term}

theorem Within.stable (ok : Within n t) (same : ∀ i, i < n → ρ i = σ i) :
    t.val ρ = t.val σ := by
  induction t <;> simp only [Within] at ok <;> simp only [Term.val] <;> grind

theorem Within.mono (ok : Within n t) (h : n ≤ k) : Within k t := by
  induction t <;> simp only [Within] at * <;> grind

theorem Realizes.stable {p : Path} {s : State} (h : Realizes p s ρ)
    (scope : Scoped p) (same : ∀ i, i < p.decls.length → ρ i = σ i) :
    Realizes p s σ := by
  refine ⟨h.1.stable same,?_,?_⟩
  · intro t m
    unfold Term.holds
    rw [← (scope.1 t m).stable same]
    exact h.2.1 t m
  · intro i t m
    rw [← (scope.2 i t m).stable same]
    exact h.2.2 i t m

end Emit
end Makoto.S1.Bridge
