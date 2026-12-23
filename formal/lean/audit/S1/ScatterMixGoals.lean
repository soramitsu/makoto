import ScatterMixSyntax
import WideMixGoals

/-! Ordered Ukehi rows. Every equal-root pair contributes one disjoint
claim, including pairs whose intervals are in reverse address order. -/
namespace Makoto.S1.ScatterMix
open Projection
open Cross (Vars Facts bounds required)
open Forest (start arrays)
open WideMix (helperRow helper_valid aliasSlot)

def Shape.entry (q : Shape) : Facts :=
  arrays q.sizes 0 ++ (List.range q.n).map (fun j => word 64 (.iv (q.idx j))) ++
    [word 8 (.iv (q.u+1))] ++ (List.range q.n).flatMap fun j =>
      [.le (.num (q.lo j)) (.iv (q.idx j)),.le (.iv (q.idx j)) (.num (q.cap j))]

def Shape.alias (q : Shape) (j : Nat) :=
  bounds (q.root j) (aliasSlot q.u j) (.iv (q.idx j)) (.num (q.stop j))

def Shape.prefix (q : Shape) (j : Nat) :=
  q.entry ++ (start q.u).grant q.u ++ (List.range j).flatMap q.alias

def Shape.names (q : Shape) (j : Nat) : Vars :=
  Forest.versions q.m 0 ++ (List.range q.n).map (fun i => ("x0_i" ++ toString i,.int)) ++
    [("x0_x",.int)] ++ (start q.u).names (2*j)

def Shape.rangeRows (q : Shape) (j : Nat) :=
  let vs := q.names j
  let hs := q.prefix j
  [row "fill" (j+2) "bounds" 1 vs hs (.le (.iv (q.idx j)) (.num (q.stop j))),
   row "fill" (j+2) "bounds" 2 vs hs (.le (.num (q.stop j)) (.len (.bv (q.root j))))]

def Shape.pre (q : Shape) (j : Nat) :=
  row "fill" (q.n+2) "precondition" (j+1) (q.names q.n) (q.prefix q.n)
    (required (q.root j) (aliasSlot q.u j))

def Shape.sep (q : Shape) (p : Nat × Nat) :=
  let l := aliasSlot q.u p.1
  let r := aliasSlot q.u p.2
  ArrayCall.apartTerm [.range l (l+1)] [.range r (r+1)]

def Shape.pairRows (q : Shape) :=
  ArrayCall.numbered ⟨q.names q.n,q.prefix q.n⟩ (q.n+2) "disjoint" (q.pairs.map q.sep)

def Shape.goals (q : Shape) :=
  let js := List.range q.n
  js.map (helperRow q.n) ++ js.flatMap q.rangeRows ++ q.pairRows ++ js.map q.pre

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

variable {i j : Nat} {ρ : Env} {q : Shape}

def Entry (q : Shape) (ρ : Env) :=
  Forest.Arrays ρ q.sizes 0 ∧ (∀ j < q.n, Word 64 (ρ.ints (q.idx j))) ∧
    Word 8 (ρ.ints (q.u+1)) ∧ ∀ j < q.n,
      ↑(q.lo j) ≤ ρ.ints (q.idx j) ∧ ρ.ints (q.idx j) ≤ ↑(q.cap j)

theorem entry_iff : Holds ρ q.entry ↔ Entry q ρ := by
  simp only [Shape.entry,Entry,holds_append,Forest.arrays_iff,holds_cons,holds_nil,and_true,
    word_iff,and_assoc]
  refine and_congr_right fun _ => and_congr ?_ (and_congr_right fun _ => ?_)
  · constructor
    · exact fun h j lt => (word_iff ρ 64 (.iv (q.idx j))).mp (h _ (List.mem_map_of_mem (List.mem_range.mpr lt)))
    intro h y m
    obtain ⟨j,lt,rfl⟩ := List.mem_map.mp m
    exact (word_iff ρ 64 (.iv (q.idx j))).mpr (h j (List.mem_range.mp lt))
  constructor
  · intro h j lt
    exact ⟨h _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr lt,List.mem_cons_self⟩),
      h _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr lt,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  intro h y m
  obtain ⟨j,lt,mem⟩ := List.mem_flatMap.mp m
  obtain ⟨l,r⟩ := h j (List.mem_range.mp lt)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact l
  exact r

theorem prefix_iff : Holds ρ (q.prefix j) ↔ Entry q ρ ∧
    Holds ρ ((start q.u).grant q.u) ∧ ∀ i < j, Holds ρ (q.alias i) := by
  rw [Shape.prefix,holds_append,holds_append,entry_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i lt _ m => h _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,m⟩)
  intro h y m
  obtain ⟨i,lt,mem⟩ := List.mem_flatMap.mp m
  exact h i (List.mem_range.mp lt) _ mem

theorem alias_iff (h : Holds ρ (q.alias j)) :
    (required (q.root j) (aliasSlot q.u j)).eval ρ 0 ↔ ρ.ints (q.idx j) < ↑(q.stop j) := by
  obtain ⟨⟨l,pos⟩,⟨r,_⟩,_,hi⟩ := Cross.bounds_iff.mp h
  rw [Cross.required_iff pos.1 hi,l,r]
  rfl

theorem sep_iff (a : Holds ρ (q.alias i)) (b : Holds ρ (q.alias j))
    (l : ρ.ints (q.idx i) < ↑(q.stop i)) (r : ρ.ints (q.idx j) < ↑(q.stop j)) :
    (q.sep (i,j)).eval ρ 0 ↔
      ↑(q.stop i) ≤ ρ.ints (q.idx j) ∨ ↑(q.stop j) ≤ ρ.ints (q.idx i) := by
  obtain ⟨⟨li,_⟩,⟨ui,_⟩,_⟩ := Cross.bounds_iff.mp a
  obtain ⟨⟨lj,_⟩,⟨uj,_⟩,_⟩ := Cross.bounds_iff.mp b
  simp only [Shape.sep,ArrayCall.apartTerm,E.eval,li,ui,lj,uj]
  exact ⟨fun h => (h.resolve_left (Int.ne_of_lt l)).resolve_left (Int.ne_of_lt r),
    fun h => .inr (.inr h)⟩

theorem valid_iff : Valid q.goals ↔
    (∀ j < q.n, Valid (q.rangeRows j)) ∧ Valid q.pairRows ∧ (∀ j < q.n, (q.pre j).valid) := by
  simp only [Shape.goals,ArrayCall.valid_append]
  constructor
  · rintro ⟨⟨⟨_,actual⟩,sep⟩,formal⟩
    exact ⟨fun _ lt _ mem => actual _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr lt,mem⟩),sep,
      fun _ lt => formal _ (List.mem_map_of_mem (List.mem_range.mpr lt))⟩
  rintro ⟨actual,sep,formal⟩
  refine ⟨⟨⟨?_,?_⟩,sep⟩,?_⟩
  · intro r hr
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hr
    exact helper_valid (List.mem_range.mp mem)
  · intro r hr
    obtain ⟨i,mem,h⟩ := List.mem_flatMap.mp hr
    exact actual i (List.mem_range.mp mem) _ h
  intro r hr
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hr
  exact formal i (List.mem_range.mp mem)


theorem Shape.within (ok : q.Safe) (entry : Entry q ρ) (lt : j < q.n) :
    ρ.ints (q.idx j) < ↑(q.stop j) :=
  Int.lt_of_le_of_lt (entry.2.2.2 j lt).2 (Int.ofNat_lt.mpr (ok.1 j (List.mem_range.mpr lt)).1)

theorem Shape.sufficient (b : q.Bounded) (ok : q.Safe) : Valid q.goals := by
  apply valid_iff.mpr
  refine ⟨?_,?_,?_⟩
  · intro j lt
    simp only [rangeRows,valid_cons,valid_nil,and_true]
    refine ⟨fun ρ h => Int.le_of_lt (within ok (prefix_iff.mp h).1 lt),fun ρ h => ?_⟩
    have len := ((prefix_iff.mp h).1.1 _ (bound b lt)).1
    rw [Nat.zero_add] at len
    change (q.stop j : Int) ≤ ↑(ρ.lists (q.root j)).length
    rw [len]
    exact Int.ofNat_le.mpr (ok.1 j (List.mem_range.mpr lt)).2
  · intro row mem
    obtain ⟨⟨e,d⟩,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨i,j⟩,pair,rfl⟩ := List.mem_map.mp (List.mem_of_getElem?
      (List.mk_mem_zipIdx_iff_getElem?.mp seen))
    obtain ⟨li,lj,_⟩ := pair_iff.mp pair
    intro ρ h
    obtain ⟨entry,_,aliases⟩ := prefix_iff.mp h
    apply (sep_iff (aliases _ li) (aliases _ lj) (within ok entry li) (within ok entry lj)).mpr
    exact (ok.2 _ pair).imp
      (fun l => Int.le_trans (Int.ofNat_le.mpr l) (entry.2.2.2 j lj).1)
      (fun l => Int.le_trans (Int.ofNat_le.mpr l) (entry.2.2.2 i li).1)
  intro j lt ρ h
  obtain ⟨entry,_,aliases⟩ := prefix_iff.mp h
  exact (alias_iff (aliases _ lt)).mpr (within ok entry lt)

end Makoto.S1.ScatterMix
