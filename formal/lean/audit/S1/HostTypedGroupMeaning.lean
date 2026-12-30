import HostTypedGroupOrder

/-! One model for the complete mutually recursive table. No value or
    guard is assumed on entry, including at malformed argument lists. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}
variable {u : Scheme} {s : Evidence} {f : SpecFn}

def Agree (p : Schema.Program) (u : Scheme) (M N : Meaning) (i : Nat) (xs : List Image) : Prop :=
  ∀ j ys, Less p u (j,ys) (i,xs) →
    @Meaning.value M j ys = @Meaning.value N j ys ∧
    @Meaning.truth M j ys = @Meaning.truth N j ys

def Controlled (p : Schema.Program) (u : Scheme) : Prop :=
  ∀ {i g}, p.specFns[i]? = some g → ∀ {xs M N}, Agree p u M N i xs →
    @mean M p (.given g xs) g.body = @mean N p (.given g xs) g.body

open Classical in
noncomputable def step (p : Schema.Program) (u : Scheme) (c : Call)
    (next : ∀ d, Less p u d c → Image) : Image :=
  match p.specFns[c.1]? with
  | none => .unit
  | some g =>
    let call := fun j ys => if h : Less p u (j,ys) c then next (j,ys) h else Image.unit
    @mean ⟨call,fun j ys => (call j ys).yes⟩ p (.given g c.2) g.body

noncomputable def value (p : Schema.Program) (u : Scheme) (i : Nat) (xs : List Image) :=
  (order p u).fix (C:=fun _ => Image) (step p u) (i,xs)

@[reducible] noncomputable def model (p : Schema.Program) (u : Scheme) : Meaning :=
  ⟨value p u,fun i xs => (value p u i xs).yes⟩

theorem follows (law : Controlled p u) : Follows p (model p u) := by
  intro i g xs idx
  suffices same : value p u i xs = @mean (model p u) p (.given g xs) g.body from
    ⟨same,iff_of_eq (congrArg Image.yes same)⟩
  rw [value,WellFounded.fix_eq]
  simp only [step,idx]
  apply law idx
  intro j ys drop
  simp only [dif_pos drop]
  exact ⟨rfl,rfl⟩

theorem unique (law : Controlled p u) (left : Follows p M) (right : Follows p N)
    (i : Nat) (xs : List Image) (bound : i < p.specFns.length) :
    @Meaning.value M i xs = @Meaning.value N i xs ∧
    @Meaning.truth M i xs = @Meaning.truth N i xs := by
  let property := fun c : Call => c.1 < p.specFns.length →
    @Meaning.value M c.1 c.2 = @Meaning.value N c.1 c.2 ∧
    @Meaning.truth M c.1 c.2 = @Meaning.truth N c.1 c.2
  suffices all : ∀ c, property c from all (i,xs) bound
  intro c
  induction c using (order p u).induction with
  | h c ih =>
    obtain ⟨i,xs⟩ := c
    intro hit
    have idx : p.specFns[i]? = some p.specFns[i] := List.getElem?_eq_getElem hit
    have agree : Agree p u M N i xs := by
      intro j ys drop
      exact ih (j,ys) drop drop.1
    have eq := law idx agree
    exact ⟨(left _ _ _ idx).1.trans (eq.trans (right _ _ _ idx).1.symm),
      propext ((left _ _ _ idx).2.trans
        ((iff_of_eq (congrArg Image.yes eq)).trans (right _ _ _ idx).2.symm))⟩

#print axioms follows
#print axioms unique
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
