import DataRankedIntervalEquation

/-! Interpret both helper layers before unfolding any interval.
    The choice of trajectory is shared by every recursive occurrence
    with the same other arguments. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Interval
open Schema
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def active (p : Program) (i : Nat) : Bool := p.specFns[i]?.any fun f => (read p i f).isSome

def known (p : Program) (i : Nat) : Bool := Helpers.known p i || active p i

variable {p : Program} {i : Nat} {f : SpecFn} {M : Meaning}

theorem row (ok : active p i = true) :
    ∃ r : FiniteChain.Link, ∀ f, p.specFns[i]? = some f →
      ∀ M, Same M (Helpers.model p) (Helpers.known p) → ∀ xs,
        @mean M p (.given f xs) f.body = r.body (@Meaning.value M i) xs := by
  obtain ⟨f,hit,someCode⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨c,code⟩ := Option.isSome_iff_exists.mp someCode
  refine ⟨link p f c (parsed code),?_⟩
  intro g atFn N same xs
  rw [hit] at atFn
  cases atFn
  exact equation code same xs

noncomputable def values (p : Program) (i : Nat) : Args → Image :=
  if Helpers.known p i then @Meaning.value (Helpers.model p) i
  else if hit : active p i = true then (row hit).choose.result else fun _ => .unit

@[reducible] noncomputable def model (p : Program) : Meaning :=
  ⟨values p,fun i xs => (values p i xs).yes⟩

theorem helpers (same : Same M (model p) (known p)) : Same M (Helpers.model p) (Helpers.known p) := by
  intro i take
  obtain ⟨v,t⟩ := same i (by simp [known,take])
  have eq : values p i = @Meaning.value (Helpers.model p) i := by rw [values,if_pos take]
  exact ⟨v.trans eq,t.trans (funext fun xs => congrArg Image.yes (congrFun eq xs))⟩

theorem supplied (same : Same M (model p) (known p)) : Extend.Holds p (known p) M := by
  intro i f xs hit take
  have prior := helpers same
  cases ready : Helpers.known p i with
  | true => exact Helpers.supplied prior i f xs hit ready
  | false =>
    obtain ⟨v,t⟩ := same i take
    have yes : active p i = true := by simpa [known,ready] using take
    rw [(row yes).choose_spec f hit M prior xs,v,t]
    change values p i xs = (row yes).choose.body (values p i) xs ∧
      ((values p i xs).yes ↔ ((row yes).choose.body (values p i) xs).yes)
    simp only [values,ready,Bool.false_eq_true,if_false,dif_pos yes]
    have eq := (row yes).choose.solvesBody xs
    exact ⟨eq,iff_of_eq (congrArg Image.yes eq)⟩

theorem inside (ok : known p i = true) : i < p.specFns.length := by
  cases h : p.specFns[i]? with
  | none => simp [known,Helpers.known,Helpers.leaf,Helpers.parent,active,h] at ok
  | some f => exact (List.getElem?_eq_some_iff.mp h).choose

#print axioms row
#print axioms helpers
#print axioms supplied
#print axioms inside
end Makoto.S1.Raw.Full.Goal.Ranked.Interval
