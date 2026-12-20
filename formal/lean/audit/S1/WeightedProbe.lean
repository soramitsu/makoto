import WeightedGuard
import WeightedReach
import GridProbe

/-! Fill the merged binders with one evaluation. Skipped subtree
cells pad the layout, but no facts about those cells are required. -/
namespace Makoto.S1.Weighted
open Projection
open Forest (Roots)
open Multi (Cell Fills fills_cons fills_append scalar bit)

def sample (l : Nest.Load) (k u : Nat) (a : Roots) : List Cell :=
  let i := l.index.atPoint k u
  [scalar i,scalar i,{number := l.value k u a}]

variable {q : Shape} {s : Scope} {ρ : Env} {k u r site t : Nat} {a : Roots}
  {l : Nest.Load} {hs : Cross.Facts} {vs : Cross.Vars}

theorem sample_fit (bound : l.Bounded q.sizes.length) (ok : Arrays q.sizes a)
    (fixed : Fixed q s k u a ρ) (valid : Valid (l.rows s.view r site t vs hs)) (pre : Holds ρ hs)
    (h : Fills ρ r (sample l k u a)) : l.Fits q.sizes k u := by
  have idx : ρ.ints r = ↑(l.index.atPoint k u) := (fills_cons.mp h).1.1
  simp only [Nest.Load.rows,valid_cons,valid_nil,and_true] at valid
  have sum : Holds ρ (Cross.asNum r (l.index.term s.last s.sum)) := by
    rw [Cross.asNum_iff]
    have small := (word_iff _ _ _).mp (valid.1 ρ pre)
    change Word 64 ((l.index.term s.last s.sum).eval ρ 0) at small
    rw [Grid.Index.eval_term _ fixed.pt] at small
    rw [idx,Grid.Index.eval_term _ fixed.pt]
    exact ⟨rfl,small⟩
  have lt : ρ.ints r < (ρ.lists (s.root l.root)).length :=
    valid.2 ρ (holds_append.mpr ⟨pre,sum⟩)
  rw [idx,fixed.current.lengths ok _ bound.1] at lt
  exact Int.ofNat_lt.mp lt

theorem sample_facts (tiny : ∀ n ∈ q.sizes, n ≤ 65535) (bound : l.Bounded q.sizes.length)
    (ok : Arrays q.sizes a) (fixed : Fixed q s k u a ρ) (fits : l.Fits q.sizes k u)
    (h : Fills ρ r (sample l k u a)) : Holds ρ (l.facts s.view r) := by
  have lt := Forest.array_size_bound tiny bound.1
  have small := Multi.fit (k := l.index.atPoint k u) (by unfold Nest.Load.Fits at fits; omega)
  obtain ⟨hit,byte⟩ := fixed.current.get bound ok fits
  simp only [sample,fills_cons,Cell.read,scalar] at h
  obtain ⟨⟨i,_⟩,⟨j,_⟩,⟨x,_⟩,_⟩ := h
  refine holds_append.mpr ⟨holds_append.mpr
    ⟨Cross.asNum_iff.mpr ?_,Cross.asNum_iff.mpr ?_⟩,?_⟩
  · change ρ.ints r = (l.index.term s.last s.sum).eval ρ 0 ∧ _
    rw [i,Grid.Index.eval_term _ fixed.pt]
    exact ⟨rfl,small⟩
  · change ρ.ints (r+1) = ρ.ints r ∧ Word 64 (ρ.ints (r+1))
    rw [i,j]
    exact ⟨rfl,small⟩
  simp only [holds_cons,holds_nil,and_true,Nest.Load.bound,Scope.view,word_iff,E.eval,j,
    show ρ.ints (r+2) = _ from x]
  rw [hit,Makoto.Seq.len,fixed.current.lengths ok _ bound.1]
  exact ⟨Int.ofNat_lt.mpr fits,rfl,byte⟩

namespace Guard

def cells (k u : Nat) (a : Roots) : Guard → List Cell
  | .cmp l h gt => sample l k u a ++ sample h k u a ++ [bit (Nest.pairValue l h gt k u a)]
  | .neg p => p.cells k u a ++ [bit (!p.eval k u a)]
  | .join e p b =>
    let y := b.eval k u a
    let right := b.cells k u a
    let rest := if e then [bit true] ++ right ++ [bit y] else right ++ [bit y,bit false]
    p.cells k u a ++ (rest ++ [bit (if p.eval k u a = e then e else y)])

theorem width (g : Guard) (k u : Nat) (a : Roots) : (g.cells k u a).length = g.binders := by
  induction g with
  | cmp => rfl
  | neg p ih => simp [cells,binders,ih]
  | join e p b ih jt => cases e <;> simp [cells,binders,ih,jt] <;> omega

variable {g : Guard}

theorem realize (tiny : ∀ n ∈ q.sizes, n ≤ 65535) (bound : g.Bounded q.sizes.length)
    (ok : Arrays q.sizes a) (fixed : Fixed q s k u a ρ) (safe : g.Safe q.sizes k u a)
    (h : Fills ρ r (g.cells k u a)) :
    Holds ρ (g.facts s r) ∧ ρ.flags (g.out r) = g.eval k u a := by
  induction g generalizing r with
  | cmp l x gt =>
    rw [cells,fills_append,fills_append] at h
    obtain ⟨⟨left,right⟩,last⟩ := h
    have first := sample_facts tiny bound.1 ok fixed safe.1 left
    have second := sample_facts tiny bound.2 ok fixed safe.2 right
    have tag : ρ.flags (r+6) = Nest.pairValue l x gt k u a := (fills_cons.mp last).1.2.1
    refine ⟨holds_append.mpr ⟨holds_append.mpr ⟨first,second⟩,Cross.holds_one.mpr ?_⟩,tag⟩
    have one := load_value bound.1 ok fixed.current fixed.pt safe.1 first
    have two := load_value bound.2 ok fixed.current fixed.pt safe.2 second
    change ρ.ints (r+5) = x.value k u a at two
    cases gt <;> simp [Nest.compareFact,E.eval,tag,Nest.pairValue,one,two]
  | neg p ih =>
    rw [cells,fills_append,width] at h
    obtain ⟨body,flag⟩ := ih bound safe h.1
    have bitOk : ρ.flags (r+p.binders) = !p.eval k u a := (fills_cons.mp h.2).1.2.1
    rw [facts,holds_append,Cross.holds_one,out_neg,eval]
    refine ⟨⟨body,?_⟩,bitOk⟩
    simp [E.eval,bitOk,flag]
  | join e p b ih jt =>
    rw [cells,fills_append,width] at h
    obtain ⟨left,flag⟩ := ih bound.1 safe.1 h.1
    have right := h.2
    rw [facts,holds_append,out_join,eval]
    refine ⟨⟨left,?_⟩,?_⟩
    · by_cases stop : p.eval k u a = e
      · apply (skipped (flag.trans stop)).mpr
        cases e <;> simp only [if_true,Bool.false_eq_true,if_false,stop,fills_append,width,
          List.length_append,List.length_cons,List.length_nil,
          fills_cons,Cell.read,bit] at right ⊢ <;> grind
      have ne : p.eval k u a = !e := by cases e <;> simp_all
      apply (taken (flag.trans ne)).mpr
      cases e
      · simp only [Bool.false_eq_true,if_false,stop,fills_append,width,List.length_append,
          List.length_cons,List.length_nil,fills_cons,Cell.read,bit] at right ⊢
        obtain ⟨⟨xs,⟨_,val,_⟩,_⟩,⟨_,last,_⟩,_⟩ := right
        obtain ⟨hs,eq⟩ := jt bound.2 (safe.2 stop) xs
        exact ⟨⟨hs,val.trans eq.symm⟩,by rw [← Nat.add_assoc] at last; exact last.trans val.symm⟩
      · simp only [if_true,stop,fills_append,width,List.length_append,List.length_singleton,
          fills_cons,Cell.read,bit] at right ⊢
        obtain ⟨⟨⟨_,xs⟩,⟨_,val,_⟩,_⟩,⟨_,last,_⟩,_⟩ := right
        obtain ⟨hs,eq⟩ := jt bound.2 (safe.2 stop) xs
        refine ⟨⟨hs,?_⟩,?_⟩ <;> unfold out at eq <;> grind
    · cases e <;> simp only [if_true,Bool.false_eq_true,if_false,fills_append,width,
        List.length_append,List.length_cons,List.length_nil,
        fills_cons,Cell.read,bit] at right ⊢ <;> grind

end Guard
end Makoto.S1.Weighted
