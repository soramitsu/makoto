import DataRankedAbsorbEquation

/-! Interpret every checked product and conjunction countdown
    simultaneously. Agreement with just those rows suffices. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Absorb
open Schema
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def known (p : Program) (i : Nat) : Bool := p.specFns[i]?.any fun f => (read i f).isSome

variable {p : Program} {i : Nat} {f : SpecFn} {M : Meaning}

theorem row (ok : known p i = true) :
    ∃ r, ∀ f, p.specFns[i]? = some f →
      ∀ M, Coherent M i → ∀ xs,
        @mean M p (.given f xs) f.body = body r (@Meaning.value M i) xs := by
  obtain ⟨f,hit,someCode⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨c,code⟩ := Option.isSome_iff_exists.mp someCode
  refine ⟨rule p f c (parsed code),?_⟩
  intro g atFn N same xs
  rw [hit] at atFn
  cases atFn
  exact equation code same xs

noncomputable def values (p : Program) (i : Nat) : Args → Image :=
  if hit : known p i = true then result (row hit).choose else fun _ => .unit

@[reducible] noncomputable def model (p : Program) : Meaning :=
  ⟨values p,fun i xs => (values p i xs).yes⟩

theorem supplied (same : Same M (model p) (known p)) : Extend.Holds p (known p) M := by
  intro i f xs hit take
  obtain ⟨v,t⟩ := same i take
  have agree : Coherent M i := by
    intro ys
    rw [v,t]
    rfl
  rw [(row take).choose_spec f hit M agree xs,v,t]
  change values p i xs = body (row take).choose (values p i) xs ∧
    ((values p i xs).yes ↔ (body (row take).choose (values p i) xs).yes)
  simp only [values,dif_pos take]
  have eq := solves (row take).choose xs
  exact ⟨eq,iff_of_eq (congrArg Image.yes eq)⟩

#print axioms row
#print axioms supplied
end Makoto.S1.Raw.Full.Goal.Ranked.Absorb
