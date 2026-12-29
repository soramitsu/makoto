import DataRankedPadded

/-! Solve the recognized forward recurrences at every argument
    and combine them with the other checked families. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Padded
open Schema Package
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def known (p : Program) (i : Nat) : Bool := p.specFns[i]?.any fun f => (read i f).isSome

variable {p : Program} {i : Nat} {f : SpecFn} {M : Meaning}

theorem row (ok : known p i = true) :
    ∃ r : FiniteChain.Link, ∀ f, p.specFns[i]? = some f →
      ∀ M xs, @mean M p (.given f xs) f.body = r.body (@Meaning.value M i) xs := by
  obtain ⟨f,hit,someCode⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨c,code⟩ := Option.isSome_iff_exists.mp someCode
  refine ⟨link p f c,?_⟩
  intro g atFn N xs
  rw [hit] at atFn
  cases atFn
  exact equation code xs

noncomputable def values (p : Program) (i : Nat) : Args → Image :=
  if hit : known p i = true then (row hit).choose.result else fun _ => .unit

@[reducible] noncomputable def model (p : Program) : Meaning :=
  ⟨values p,fun i xs => (values p i xs).yes⟩

theorem supplied (same : Same M (model p) (known p)) : Extend.Holds p (known p) M := by
  intro i f xs hit take
  obtain ⟨v,t⟩ := same i take
  rw [(row take).choose_spec f hit M xs,v,t]
  change values p i xs = (row take).choose.body (values p i) xs ∧
    ((values p i xs).yes ↔ ((row take).choose.body (values p i) xs).yes)
  simp only [values,dif_pos take]
  have eq := (row take).choose.solvesBody xs
  exact ⟨eq,iff_of_eq (congrArg Image.yes eq)⟩

theorem inside (ok : known p i = true) : i < p.specFns.length := by
  obtain ⟨f,hit,_⟩ := (Option.any_eq_true ..).mp ok
  exact (List.getElem?_eq_some_iff.mp hit).choose

def check : Supply.Check := Supply.add Interval.check known

theorem sound : Supply.Sound check := Supply.merge Interval.sound model inside supplied

theorem existsMeaning {pending : Nat → Bool} {u : Plan} (ok : check p pending u = true) :
    Supply.Solvable p pending := sound ok

theorem modeled {u : Plan} (ok : Supply.complete check p u = true) : ∃ M, Follows p M :=
  Supply.modeled sound ok

#print axioms row
#print axioms supplied
#print axioms sound
#print axioms existsMeaning
#print axioms modeled
end Makoto.S1.Raw.Full.Goal.Ranked.Padded
