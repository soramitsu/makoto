import ArrayGoals
import WindowFrame

/-! Bridge from the ordered Ukehi disjointness rows to checked loans.
Each arithmetic variable denotes the value actually loaded by the
projection. The static path test accounts for identical empty ranges,
for which the arithmetic disjunction alone would be too weak. -/
namespace Makoto.S1.ArrayCall
open Projection Loans

variable {ρ : Env} {s : Frame} {n i k : Nat} {g h : Loan} {gs : List Loan}

def Aligned (ρ : Env) (s : Frame) (i : Nat) : Prop :=
  index s i = some (ρ.ints i).toNat ∧ 0 ≤ ρ.ints i

def Linked (ρ : Env) (s : Frame) (n : Nat) (g : Loan) : Prop :=
  Window.Valid s 0 n g ∧
    match g.place.path with
    | [.index i] => Aligned ρ s i
    | [.range l h] => Aligned ρ s l ∧ Aligned ρ s h
    | _ => False

theorem Linked.valid (ok : Linked ρ s n g) : Window.Valid s 0 n g := ok.1

theorem Aligned.value (ok : Aligned ρ s i) (idx : index s i = some k) : ρ.ints i = ↑k := by
  have eq := Option.some.inj (ok.1.symm.trans idx)
  have pos := ok.2
  omega

def paths : List Proj → List Proj → Bool
  | [.range a b],[.range c d] => a != c || b != d
  | _,_ => true

def freshPair (g h : Loan) :=
  if g.exclusive || h.exclusive then paths g.place.path h.place.path else true

def distinct : List Loan → Bool
  | [] => true
  | g :: gs => gs.all (freshPair g) && distinct gs

private theorem conditions (left : Linked ρ s n g) (right : Linked ρ s n h) :
    (g.place.path ≠ h.place.path ∧ ∀ k, Window.covers s g k → ¬Window.covers s h k) ↔
      paths g.place.path h.place.path = true ∧ (apartTerm g.place.path h.place.path).eval ρ 0 := by
  obtain ⟨va,ea⟩ := left
  obtain ⟨vb,eb⟩ := right
  cases va with
  | @elem i ex slot k idx hk =>
    change Aligned ρ s slot at ea
    cases vb with
    | @elem j ey other m pos hm =>
      change Aligned ρ s other at eb
      simp [Window.atIndex,Window.covers,paths,apartTerm,E.eval,idx,pos,
        ea.value idx,eb.value pos]
      grind
    | range j ey b lb rb ob hb =>
      change Aligned ρ s b.start ∧ Aligned ρ s b.stop at eb
      simp [Window.atIndex,Window.slice,Window.covers,paths,apartTerm,outside,E.eval,
        idx,lb,rb,ea.value idx,eb.1.value lb,eb.2.value rb]
      omega
  | range i ex a la ra oa ha =>
    change Aligned ρ s a.start ∧ Aligned ρ s a.stop at ea
    cases vb with
    | @elem j ey other m pos hm =>
      change Aligned ρ s other at eb
      simp [Window.atIndex,Window.slice,Window.covers,paths,apartTerm,outside,E.eval,
        pos,la,ra,eb.value pos,ea.1.value la,ea.2.value ra]
      constructor
      · intro off
        have hit := off m
        omega
      · intro off k
        omega
    | range j ey b lb rb ob hb =>
      change Aligned ρ s b.start ∧ Aligned ρ s b.stop at eb
      simp [Window.slice,Window.covers,paths,apartTerm,E.eval,la,ra,lb,rb,
        ea.1.value la,ea.2.value ra,eb.1.value lb,eb.2.value rb,Kind.denote]
      constructor
      · rintro ⟨ne,off⟩
        have l := off a.lo
        have r := off b.lo
        exact ⟨by grind,by omega⟩
      · rintro ⟨ne,off⟩
        exact ⟨by grind,fun k => by omega⟩


theorem pair_iff (left : Linked ρ s n g) (right : Linked ρ s n h) :
    apart s g h = true ↔ freshPair g h = true ∧ Holds ρ (pairTerm g h) := by
  rw [Window.apart_iff left.valid right.valid,Window.Independent,freshPair,pairTerm]
  by_cases active : (g.exclusive || h.exclusive) = true
  · rw [if_pos active,if_pos active,holds_cons]
    simp only [Bool.or_eq_true] at active
    simp only [active, true_implies,holds_nil,and_true]
    exact conditions left right
  rw [if_neg active,if_neg active]
  simp only [Bool.or_eq_true] at active
  simp [active,holds_nil]

private theorem holds_flat :
    Holds ρ (gs.flatMap (pairTerm g)) ↔ ∀ h ∈ gs, Holds ρ (pairTerm g h) := by
  constructor
  · intro all h mem t row
    exact all t (List.mem_flatMap.mpr ⟨h,mem,row⟩)
  · intro all t mem
    obtain ⟨h,seen,row⟩ := List.mem_flatMap.mp mem
    exact all h seen t row

theorem pairwise_iff (ok : ∀ g ∈ gs, Linked ρ s n g) :
    pairs s gs = true ↔ distinct gs = true ∧ Holds ρ (pairTerms gs) := by
  induction gs with
  | nil => simp [pairs,distinct,pairTerms,holds_nil]
  | cons g gs ih =>
    have left := ok g List.mem_cons_self
    have rest := fun h (mem : h ∈ gs) => ok h (List.mem_cons_of_mem _ mem)
    rw [pairs,Bool.and_eq_true,List.all_eq_true,distinct,Bool.and_eq_true,List.all_eq_true,
      pairTerms,holds_append,holds_flat,ih rest]
    constructor
    · rintro ⟨all,fresh,rows⟩
      have each := fun h (mem : h ∈ gs) => (pair_iff left (rest h mem)).mp (all h mem)
      exact ⟨⟨fun h mem => (each h mem).1,fresh⟩,fun h mem => (each h mem).2,rows⟩
    · rintro ⟨⟨each,fresh⟩,all,rows⟩
      exact ⟨fun h mem => (pair_iff left (rest h mem)).mpr ⟨each h mem,all h mem⟩,fresh,rows⟩

theorem pairwise (ok : ∀ g ∈ gs, Linked ρ s n g) (fresh : distinct gs = true)
    (rows : Holds ρ (pairTerms gs)) : pairs s gs = true :=
  (pairwise_iff ok).mpr ⟨fresh,rows⟩

end Makoto.S1.ArrayCall
