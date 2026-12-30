import DataRankedLiteral

/-! Interpret every recognized finite recurrence in place. The
    choice below zero supplies one model, and all models agree at
    canonical arguments with nonnegative indices. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def accepts (i : Nat) (f : SpecFn) : Bool :=
  (readFrame i f).isSome || (readLiteral i f).isSome

def known (p : Program) (i : Nat) : Bool := p.specFns[i]?.any (accepts i)

def Describes (p : Program) (i : Nat) (f : SpecFn) (c : Cursor) : Prop :=
  ∀ M xs, @mean M p (.given f xs) f.body = c.body (@Meaning.value M i) xs

variable {p : Program} {i id : Nat} {f : SpecFn} {c : Cursor} {M N : Meaning} {t : Spec}

theorem recognized (ok : known p i = true) :
    ∃ c, ∀ f, p.specFns[i]? = some f → Describes p i f c := by
  obtain ⟨f,atFn,read⟩ := (Option.any_eq_true ..).mp ok
  rcases Bool.or_eq_true_iff.mp read with a | b
  · obtain ⟨⟨id,t⟩,hit⟩ := Option.isSome_iff_exists.mp a
    refine ⟨cursor3 p f id t,?_⟩
    intro g eq
    rw [atFn] at eq
    cases eq
    exact fun _ => equation3 hit
  · obtain ⟨⟨id,t⟩,hit⟩ := Option.isSome_iff_exists.mp b
    refine ⟨cursor2 p f id t (finite2 hit),?_⟩
    intro g eq
    rw [atFn] at eq
    cases eq
    exact fun _ => equation2 hit

noncomputable def values (p : Program) (i : Nat) : Args → Image :=
  if hit : known p i = true then (recognized hit).choose.result else fun _ => .unit

@[reducible] noncomputable def model (p : Program) : Meaning :=
  ⟨values p,fun i xs => (values p i xs).yes⟩

theorem supplied (same : Same M (model p) (known p)) : Extend.Holds p (known p) M := by
  intro i f xs hit take
  obtain ⟨val,truth⟩ := same i take
  have desc := (recognized take).choose_spec f hit M xs
  rw [desc,val,truth]
  change values p i xs = (recognized take).choose.body (values p i) xs ∧
    ((values p i xs).yes ↔ ((recognized take).choose.body (values p i) xs).yes)
  simp only [values,dif_pos take]
  have eq := (recognized take).choose.solvesBody xs
  exact ⟨eq,iff_of_eq (congrArg Image.yes eq)⟩

theorem agreeOn (desc : Describes p i f c) (hit : p.specFns[i]? = some f)
    (ok : accepts i f = true) (left : Extend.Holds p (known p) M)
    (right : Extend.Holds p (known p) N) (xs : Args) {n : Int} (lo : 0 ≤ n) :
    @Meaning.value M i (c.put xs n) = @Meaning.value N i (c.put xs n) ∧
    @Meaning.truth M i (c.put xs n) = @Meaning.truth N i (c.put xs n) := by
  have take : known p i = true := (Option.any_eq_true ..).mpr ⟨f,hit,ok⟩
  have lm := fun ys => left i f ys hit take
  have rn := fun ys => right i f ys hit take
  have l := c.forced (f := @Meaning.value M i) (fun ys => (lm ys).1.trans (desc _ ys)) xs lo
  have r := c.forced (f := @Meaning.value N i) (fun ys => (rn ys).1.trans (desc _ ys)) xs lo
  refine ⟨l.trans r.symm,?_⟩
  rw [propext (lm _).2,propext (rn _).2,← (lm _).1,← (rn _).1,l,r]

theorem frameAgreement (hit : p.specFns[i]? = some f) (ok : readFrame i f = some (id,t))
    (left : Follows p M) (right : Follows p N) (xs : Args) {n : Int} (lo : 0 ≤ n) :
    @Meaning.value M i (put3 xs n) = @Meaning.value N i (put3 xs n) :=
  (agreeOn (c := cursor3 p f id t) (M := M) (N := N) (fun _ => equation3 ok) hit
    (by simp [accepts,ok]) (fun _ _ _ h _ => left _ _ _ h)
    (fun _ _ _ h _ => right _ _ _ h) xs lo).1

theorem literalAgreement (hit : p.specFns[i]? = some f) (ok : readLiteral i f = some (id,t))
    (left : Follows p M) (right : Follows p N) (xs : Args) {n : Int} (lo : 0 ≤ n) :
    @Meaning.value M i (put2 xs n) = @Meaning.value N i (put2 xs n) :=
  (agreeOn (c := cursor2 p f id t (finite2 ok)) (M := M) (N := N) (fun _ => equation2 ok) hit
    (by simp [accepts,ok]) (fun _ _ _ h _ => left _ _ _ h)
    (fun _ _ _ h _ => right _ _ _ h) xs lo).1

#print axioms recognized
#print axioms supplied
#print axioms agreeOn
#print axioms frameAgreement
#print axioms literalAgreement
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
