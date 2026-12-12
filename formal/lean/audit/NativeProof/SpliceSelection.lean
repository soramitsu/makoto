import audit.NativeProof.ContiguousSplice

/-! Soundness of fact selection for the two adjacent write-backs. Names
denote closed terms in a single environment. Equalities in disjunctions,
implications, quantifiers and other unrecognized propositions yield no facts.
The original hypotheses, never the rewritten goal, supply the facts. -/
namespace NativeProof.SpliceSelection
open NativeProof.GuardedSplice Makoto.Seq

abbrev NameId := Nat

inductive Scalar where
  | var : NameId → Scalar
  | zero
  | len : NameId → Scalar
  | sub : Scalar → Scalar → Scalar
  deriving DecidableEq

structure Split where
  old : NameId
  new : NameId
  left : NameId
  right : NameId
  a : Scalar
  b : Scalar
  c : Scalar
  d : Scalar
  deriving DecidableEq

inductive Fact where
  | eq : Scalar → Scalar → Fact
  | le : Scalar → Scalar → Fact
  | sameList : NameId → NameId → Fact
  | write : Split → Fact
  | opaqueFact : NameId → Fact
  | both : Fact → Fact → Fact
  deriving DecidableEq

variable {α : Type}

structure Env (α : Type) where
  int : NameId → Int
  list : NameId → List α
  other : NameId → Prop

def value (e : Env α) : Scalar → Int
  | .var x => e.int x
  | .zero => 0
  | .len x => len (e.list x)
  | .sub x y => value e x - value e y

def holds (e : Env α) : Fact → Prop
  | .eq x y => value e x = value e y
  | .le x y => value e x ≤ value e y
  | .sameList x y => e.list x = e.list y
  | .write s => e.list s.new =
      splice (splice (e.list s.old) (value e s.a) (value e s.b) (e.list s.left))
        (value e s.c) (value e s.d) (e.list s.right)
  | .opaqueFact p => e.other p
  | .both x y => holds e x ∧ holds e y

def atoms : Fact → List Fact
  | .both a b => atoms a ++ atoms b
  | f => [f]

theorem atoms_sound (e : Env α) (p : Fact) (ok : holds e p) :
    ∀ f ∈ atoms p, holds e f := by
  induction p with
  | both x y ihx ihy =>
    intro f member
    cases List.mem_append.mp member with
    | inl l => exact ihx ok.1 f l
    | inr r => exact ihy ok.2 f r
  | _ => simp only [atoms, List.mem_singleton]; intro f hf; subst f; exact ok

abbrev TrueFacts (e : Env α) (fs : List Fact) := ∀ f ∈ fs, holds e f

theorem conjuncts_sound (e : Env α) (hyps : List Fact) (ok : TrueFacts e hyps) :
    TrueFacts e (hyps.flatMap atoms) := by
  intro f hf
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hf
  exact atoms_sound e p (ok p hp) f h

def same (fs : List Fact) (x y : Scalar) : Bool :=
  decide (x = y) || decide (Fact.eq x y ∈ fs) || decide (Fact.eq y x ∈ fs)

def linked (fs : List Fact) (x y : Scalar) : Bool :=
  same fs x y || fs.any fun
    | .eq u v => (decide (u = x) && same fs v y) || (decide (v = x) && same fs u y)
    | _ => false

def sameList (fs : List Fact) (x y : NameId) : Bool :=
  decide (x = y) || decide (Fact.sameList x y ∈ fs) || decide (Fact.sameList y x ∈ fs)

variable {e : Env α} {fs : List Fact}

theorem same_sound (ok : TrueFacts e fs) {x y} (h : same fs x y = true) :
    value e x = value e y := by
  simp only [same, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | xy) | yx
  · rfl
  · exact ok _ xy
  · exact Eq.symm (ok _ yx)

theorem list_sound (ok : TrueFacts e fs) {x y} (h : sameList fs x y = true) :
    e.list x = e.list y := by
  simp only [sameList, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | xy) | yx
  · rfl
  · exact ok _ xy
  · exact Eq.symm (ok _ yx)

theorem linked_sound (ok : TrueFacts e fs) {x y} (h : linked fs x y = true) :
    value e x = value e y := by
  simp only [linked, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with direct | ⟨p,hp,edge⟩
  · exact same_sound ok direct
  cases p <;> simp only [Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at edge
  rcases edge with ⟨rfl,k⟩ | ⟨rfl,k⟩
  · exact Eq.trans (ok _ hp) (same_sound ok k)
  · exact Eq.trans (Eq.symm (ok _ hp)) (same_sound ok k)

def selected (fs : List Fact) (s : Split) : Bool :=
  decide (Fact.write s ∈ fs) && same fs s.a .zero && linked fs s.b s.c &&
  linked fs s.d (.len s.old) && decide (Fact.le s.a s.b ∈ fs) &&
  decide (Fact.le s.c s.d ∈ fs) && same fs (.len s.left) (.sub s.b s.a) &&
  same fs (.len s.right) (.sub s.d s.c)

variable [Inhabited α]

/-- All four possible half observations, including equality aliases.
There are no semantic guard premises beyond the original true context. -/
theorem selected_sound (ok : TrueFacts e fs) {s : Split} (h : selected fs s = true)
    (src : NameId) (i : Scalar) :
    (same fs i s.b = true →
      (sameList fs src s.new = true →
        subrange (e.list src) 0 (value e i) = e.list s.left) ∧
      (sameList fs src s.old = true →
        subrange (e.list src) 0 (value e i) =
          list_slice (e.list s.old) (value e s.a) (value e s.b))) ∧
    (same fs i s.c = true →
      (sameList fs src s.new = true →
        subrange (e.list src) (value e i) (len (e.list src)) = e.list s.right) ∧
      (sameList fs src s.old = true →
        subrange (e.list src) (value e i) (len (e.list src)) =
          list_slice (e.list s.old) (value e s.c) (value e s.d))) := by
  simp only [selected, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨w, a⟩, bc⟩, d⟩, ab⟩, cd⟩, l⟩, r⟩ := h
  obtain ⟨_, _, nl, nr, ol, oright, _⟩ :=
    contiguous (e.list s.old) (e.list s.new) (e.list s.left) (e.list s.right)
      (value e s.a) (value e s.b) (value e s.c) (value e s.d)
      ⟨same_sound ok a, ok _ ab, linked_sound ok bc, ok _ cd, linked_sound ok d,
        same_sound ok l, same_sound ok r⟩ (ok _ w)
  constructor
  · intro endpoint
    rw [same_sound ok endpoint]
    constructor
    · intro alias; rw [list_sound ok alias]; exact nl
    · intro alias; rw [list_sound ok alias]; exact ol
  · intro endpoint
    rw [same_sound ok endpoint]
    constructor
    · intro alias; rw [list_sound ok alias]; exact nr
    · intro alias; rw [list_sound ok alias]; exact oright

end NativeProof.SpliceSelection
