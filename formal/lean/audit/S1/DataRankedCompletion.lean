import DataRankedFoundation

/-! Solve disjoint sets of equations using a known model and ranked
    recursion. The remaining equations are checked in the resulting
    interpretation. No permutation of the original table is needed. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Foundation
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def reserved (known pending : Nat → Bool) (i : Nat) : Bool := known i || pending i

def check (p : Program) (known pending : Nat → Bool) (u : Plan) : Bool :=
  Residual.check p (reserved known pending) u &&
    p.specFns.zipIdx.all fun (_,i) => !(known i && pending i)

@[reducible] noncomputable def fill (p : Program) (s : Foundation) (pending : Nat → Bool)
    (u : Plan) (b : Meaning) : Meaning :=
  Residual.fill p (reserved s.known pending) u (Independent.overlay s.known s.answers b)

variable {p : Program} {s : Foundation} {pending : Nat → Bool} {u : Plan}
    {M N : Meaning} {i : Nat} {f : SpecFn}

theorem disjoint (ok : check p s.known pending u = true) (hit : p.specFns[i]? = some f)
    (yes : s.known i = true) : pending i = false := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (f,i)
    (List.mem_zipIdx_iff_getElem?.mpr hit)
  simpa [yes] using row

theorem solved (valid : Valid p s) (ok : check p s.known pending u = true) (b : Meaning) :
    Extend.Holds p (Extend.rest pending) (fill p s pending u b) ∧
      Same (fill p s pending u b) b (fun i => Residual.declared p i && pending i) := by
  obtain ⟨sat,base⟩ := Residual.solved (Bool.and_eq_true_iff.mp ok).1
    (Independent.overlay s.known s.answers b)
  have prior : Extend.Holds p s.known (fill p s pending u b) := by
    apply (valid _).mp
    intro i take
    obtain ⟨a,h⟩ := base i (by simp [reserved,take])
    exact ⟨a.trans (if_pos take),h.trans (if_pos take)⟩
  constructor
  · intro i f xs hit take
    cases yes : s.known i with
    | true => exact prior i f xs hit yes
    | false => exact sat i f xs hit (by simpa [Extend.rest,reserved,yes] using take)
  · intro i hit
    obtain ⟨inside,take⟩ := Bool.and_eq_true_iff.mp hit
    have bound : i < p.specFns.length := of_decide_eq_true inside
    have no : ¬s.known i = true := by
      intro yes
      have miss := disjoint ok (List.getElem?_eq_getElem bound) yes
      simp [take] at miss
    obtain ⟨a,h⟩ := base i (by simp [reserved,take])
    exact ⟨a.trans (if_neg no),h.trans (if_neg no)⟩

theorem determined (valid : Valid p s) (ok : check p s.known pending u = true)
    (left : Extend.Holds p (Extend.rest pending) M)
    (right : Extend.Holds p (Extend.rest pending) N)
    (base : Same M N (fun i => Residual.declared p i && pending i)) :
    Same M N (Residual.declared p) := by
  have previous (T : Meaning) (held : Extend.Holds p (Extend.rest pending) T) :
      Same T s.answers s.known :=
    (valid T).mpr fun i f xs hit take => held i f xs hit (by simp [Extend.rest,disjoint ok hit take])
  have eq := fun i hit => previous M left i hit
  have eq' := fun i hit => previous N right i hit
  have small := (Bool.and_eq_true_iff.mp ok).1
  let mask := fun j => Residual.declared p j && reserved s.known pending j
  have free : Extend.Free p mask (u.rank p) := by
    intro i f hit out xs A B agree
    have inside : Residual.declared p i = true :=
      decide_eq_true (List.getElem?_eq_some_iff.mp hit).choose
    exact Residual.checked small hit (by simpa [mask,inside] using out) agree
  have same : Same M N mask := by
    intro i hit
    obtain ⟨inside,both⟩ := Bool.and_eq_true_iff.mp hit
    rcases Bool.or_eq_true_iff.mp both with yes | assigned
    · exact ⟨(eq i yes).1.trans (eq' i yes).1.symm,(eq i yes).2.trans (eq' i yes).2.symm⟩
    · exact base i (by simp [inside,assigned])
  have narrow (T : Meaning) (held : Extend.Holds p (Extend.rest pending) T) :
      Extend.Holds p (Extend.rest mask) T := by
    intro i f xs hit choose
    have inside : Residual.declared p i = true :=
      decide_eq_true (List.getElem?_eq_some_iff.mp hit).choose
    simp [Extend.rest,mask,reserved,inside] at choose
    exact held i f xs hit (by simp [Extend.rest,choose.2])
  intro i inside
  have cmp := fun xs => Extend.uniqueRest free same (narrow M left) (narrow N right)
    i xs (of_decide_eq_true inside)
  exact ⟨funext fun xs => (cmp xs).1,funext fun xs => (cmp xs).2⟩

theorem possible (valid : Valid p s) (ok : check p s.known pending u = true) :
    (∃ M, Follows p M) ↔ ∃ b, Extend.Holds p pending (fill p s pending u b) := by
  constructor
  · rintro ⟨M,all⟩
    obtain ⟨sat,base⟩ := solved valid ok M
    have agree := determined valid ok sat (fun i f xs hit _ => all i f xs hit) base
    refine ⟨M,?_⟩
    intro i f xs hit _
    have row := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
    have covered := List.all_eq_true.mp row.2 f (List.mem_of_getElem? hit)
    have eq := agree.mean (p := p) f.body (.given f xs) covered
    obtain ⟨a,h⟩ := agree i (decide_eq_true (List.getElem?_eq_some_iff.mp hit).choose)
    rw [a,h,eq]
    exact all i f xs hit
  · rintro ⟨b,residual⟩
    refine ⟨fill p s pending u b,?_⟩
    intro i f xs hit
    cases choice : pending i with
    | true => exact residual i f xs hit choice
    | false => exact (solved valid ok b).1 i f xs hit (by simp [Extend.rest,choice])

#print axioms possible
#print axioms solved
#print axioms determined
end Makoto.S1.Raw.Full.Goal.Ranked.Foundation
