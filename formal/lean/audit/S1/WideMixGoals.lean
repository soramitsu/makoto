import WideMixSyntax
import ForestOuter
import ForestProbe

/-! Regenerate all helper bounds, then the caller's two range checks
per root and one precondition per formal. Distinguish the runtime
local index from the declaration index, which includes cr0. -/
namespace Makoto.S1.WideMix
open Projection
open Cross (Vars Facts asNum bounds required)
open Forest (start inputs entry)

def helperVars (n : Nat) : Vars :=
  (List.range n).map (fun j => ("x0_d" ++ toString j,.bytes)) ++ [("x0_z",.int)]

def helperEntry (n : Nat) : Facts :=
  (List.range n).map (fun j => sliceWF (.bv j)) ++ [word 8 (.iv n)] ++
    (List.range n).map Chain.positive

private def mark (r u : Nat) : Facts :=
  asNum u (.num 0) ++ [.lt (.iv u) (.len (.bv r))]

private def load (n : Nat) : Facts :=
  mark 0 (n+1) ++ [.eq (.iv (n+2)) (.get (.bv 0) (.iv (n+1))),word 8 (.iv (n+2))]

private def unbox (n : Nat) : Facts :=
  mark 1 (n+3) ++ [.eq (.iv (n+4)) (.iv n),word 8 (.iv (n+4)),
    .bytesEq (.bv (n+5)) (.update (.bv 1) (.iv (n+3)) (.iv (n+4))),sliceWF (.bv (n+5))]

private def store (n j : Nat) : Facts :=
  let u := n+2+2*j
  mark j u ++ [.bytesEq (.bv (u+1)) (.update (.bv j) (.iv u) (.iv (n+2))),sliceWF (.bv (u+1))]

def helperRow (n j : Nat) : Row :=
  let s := if j = 0 then 0 else if j = 1 then 2 else 2*j+1
  let past := List.range' 2 (j-2)
  let vs := if j = 0 then [] else [ArrayCall.temp 0,("x0_y",Kind.int)] ++
    if j = 1 then [] else [ArrayCall.temp 1,ArrayCall.temp 2,("x1_d1",Kind.bytes)] ++
      past.flatMap (fun r => [ArrayCall.temp (r+1),("x1_d" ++ toString r,.bytes)])
  let hs := if j = 0 then [] else load n ++
    if j = 1 then [] else unbox n ++ past.flatMap (store n)
  row "put" s "bounds" 1 (helperVars n ++ vs) (helperEntry n ++ hs)
    (.lt (.num 0) (.len (.bv j)))

def aliasSlot (n j : Nat) := n+5+2*j

def Shape.alias (q : Shape) (j : Nat) :=
  bounds j (aliasSlot q.n j) (.iv q.n) (.num (q.stop j))

def Shape.prefix (q : Shape) (j : Nat) :=
  entry q.sizes q.limit ++ (start q.n).grant q.n ++ (List.range j).flatMap q.alias

def names (n j : Nat) := inputs n ++ (start n).names (2*j)

def Shape.rangeRows (q : Shape) (j : Nat) :=
  let vs := names q.n j
  let hs := q.prefix j
  [row "fill" (j+2) "bounds" 1 vs hs (.le (.iv q.n) (.num (q.stop j))),
   row "fill" (j+2) "bounds" 2 vs hs (.le (.num (q.stop j)) (.len (.bv j)))]

def Shape.pre (q : Shape) (j : Nat) :=
  row "fill" (q.n+2) "precondition" (j+1) (names q.n q.n) (q.prefix q.n)
    (required j (aliasSlot q.n j))

def Shape.goals (q : Shape) :=
  let js := List.range q.n
  js.map (helperRow q.n) ++ js.flatMap q.rangeRows ++ js.map q.pre

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

variable {n j : Nat} {ρ : Env} {q : Shape}

theorem helper_valid (lt : j < n) : (helperRow n j).valid := by
  intro τ h
  exact (holds_append.mp (holds_append.mp h).1).2 (Chain.positive j) (List.mem_map_of_mem (List.mem_range.mpr lt))

theorem valid_iff : Valid q.goals ↔
    (∀ j < q.n, Valid (q.rangeRows j)) ∧ (∀ j < q.n, (q.pre j).valid) := by
  simp only [Shape.goals,ArrayCall.valid_append]
  constructor
  · rintro ⟨⟨_,actual⟩,formal⟩
    exact ⟨fun _ lt _ mem => actual _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr lt,mem⟩),
      fun _ lt => formal _ (List.mem_map_of_mem (List.mem_range.mpr lt))⟩
  rintro ⟨actual,formal⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hr
    exact helper_valid (List.mem_range.mp mem)
  · intro r hr
    obtain ⟨i,mem,h⟩ := List.mem_flatMap.mp hr
    exact actual i (List.mem_range.mp mem) _ h
  intro r hr
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hr
  exact formal i (List.mem_range.mp mem)

theorem prefix_iff : Holds ρ (q.prefix j) ↔ Forest.Entry ρ q.sizes q.limit ∧
    Holds ρ ((start q.n).grant q.n) ∧ ∀ i < j, Holds ρ (q.alias i) := by
  rw [Shape.prefix,holds_append,holds_append,Forest.entry_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i lt _ m => h _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,m⟩)
  intro h y m
  obtain ⟨i,lt,mem⟩ := List.mem_flatMap.mp m
  exact h i (List.mem_range.mp lt) _ mem

theorem alias_iff (h : Holds ρ (q.alias j)) :
    (required j (aliasSlot q.n j)).eval ρ 0 ↔ ρ.ints q.n < ↑(q.stop j) := by
  obtain ⟨⟨l,pos⟩,⟨r,_⟩,_,hi⟩ := Cross.bounds_iff.mp h
  rw [Cross.required_iff pos.1 hi,l,r]
  rfl

theorem Shape.sufficient (ok : q.Safe) : Valid q.goals := by
  apply valid_iff.mpr
  constructor
  · intro j lt
    obtain ⟨le,bound⟩ := ok _ (List.mem_range.mpr lt)
    simp only [rangeRows,valid_cons,valid_nil,and_true]
    refine ⟨fun ρ h => ?_,fun ρ h => ?_⟩
    · exact Int.le_trans (prefix_iff.mp h).1.2.2.2 (Int.ofNat_le.mpr (Nat.le_of_lt le))
    have len := ((prefix_iff.mp h).1.1 j lt).1
    rw [Nat.zero_add] at len
    change (q.stop j : Int) ≤ ↑(ρ.lists j).length
    exact Int.ofNat_le.mpr (len.symm ▸ bound)
  intro j lt ρ h
  obtain ⟨entry,_,aliases⟩ := prefix_iff.mp h
  exact (alias_iff (aliases _ lt)).mpr
    (Int.lt_of_le_of_lt entry.2.2.2 (Int.ofNat_lt.mpr (ok _ (List.mem_range.mpr lt)).1))

end Makoto.S1.WideMix
