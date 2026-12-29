import DataGoalGen

/-! A change of executable bodies cannot change the interpretation
    of an existing obligation. Fix the meanings of specification
    functions and the table of types. The generator may still
    produce different obligations, so compare those separately. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p q : Program}

private theorem transferCarrier {t : Ty} {x : Image} (same : p.types = q.types)
    (h : Fit p false t x) : Fit q false t x := by
  induction h with
  | unit => exact .unit
  | bool => exact .bool
  | int ok => exact .int ok
  | math => exact .math
  | box _ ih => exact .box ih
  | list len _ ih => exact .list len ih
  | slice _ _ ih => exact .slice (by intro h; contradiction) ih
  | none => exact .none
  | some _ ih => exact .some ih
  | record found len _ ih => exact .record (same ▸ found) len ih
  | variant found low len _ ih => exact .variant (same ▸ found) low len ih

theorem Fit.carrier (same : p.types = q.types) (t : Ty) (x : Image) :
    Fit p false t x ↔ Fit q false t x :=
  ⟨transferCarrier same,transferCarrier same.symm⟩

theorem zeros (same : p.types = q.types) (n : Nat) :
    zero p n = zero q n := by
  induction n with
  | zero => funext t; simp only [zero]
  | succ n ih =>
    funext t
    cases t <;> simp only [zero,same,ih]

theorem strips (same : p.types = q.types) (n : Nat) :
    Static.strip p n = Static.strip q n := by
  induction n with
  | zero => funext t; simp only [Static.strip]
  | succ n ih =>
    funext t
    cases t <;> simp only [Static.strip,same,ih]

/-- Compare the complete ordered list, including sites, classes and
    binder metadata. Two failed generations never count as agreement. -/
private def equalRow (a b : Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Obligation.mk.injEq]
  infer_instance

def equalRows (p q : Program) (f : Func) : Bool :=
  letI : DecidableEq Obligation := equalRow
  match goals p f, goals q f with
  | some gs, some hs => decide (gs = hs)
  | _,_ => false

theorem equalRows.sound {f : Func} (eq : equalRows p q f = true) :
    ∃ gs, goals p f = some gs ∧ goals q f = some gs := by
  letI : DecidableEq Obligation := equalRow
  unfold equalRows at eq
  split at eq <;> try contradiction
  rename_i gs hs one two
  exact ⟨gs,one,by rw [of_decide_eq_true eq,two]⟩

variable [Meaning]

theorem Term.withTypes (same : p.types = q.types) (t : Term) (ρ : Valuation) :
    t.sem p ρ = t.sem q ρ := by
  induction t generalizing ρ <;>
    simp only [Term.sem, *, Fit.carrier same,Valuation.opened,Goal.inside,default,payloadType,
      Static.payload,zeros same,strips same]
  case ite _ _ _ ih _ _ => rw [ih ρ]

theorem Obligation.withTypes (same : p.types = q.types) (g : Obligation) :
    g.Valid p ↔ g.Valid q := by
  simp only [Valid,Term.holds,Fit.carrier same,Term.withTypes same]

#print axioms Obligation.withTypes
end Makoto.S1.Raw.Full.Goal
