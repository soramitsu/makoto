import ScatterMixGoals
import MultiModels

/-! Build a granting valuation for every legal index tuple. Taking all
maxima forces nonempty in-bounds views. Taking all minima forces static
separation for every pair because these views are then widest. -/
namespace Makoto.S1.ScatterMix
open Projection
open Forest (size start)
open Multi (zeros fit array_zero)
open WideMix (aliasSlot)

variable {q : Shape} {j : Nat} {k : Nat → Nat}

def Shape.probe (q : Shape) (k : Nat → Nat) : Env :=
  Chain.pick {
    lists := fun r => zeros (size q.sizes r)
    ints := fun i =>
      if i < q.u+1 then k (i-q.m) else if i < q.u+5 then 0 else
      let d := i-(q.u+5)
      if d % 2 = 0 then k (d/2) else q.stop (d/2)
  } (q.u+2)

theorem Shape.index (q : Shape) (k : Nat → Nat) (lt : j < q.n) :
    (q.probe k).ints (q.idx j) = ↑(k j) := by
  simp [probe,Chain.pick,idx,u,show q.m+j < q.m+q.n-1+1 by omega]

theorem Shape.length (q : Shape) (k : Nat → Nat) (j : Nat) :
    ((q.probe k).lists j).length = size q.sizes j := List.length_replicate

theorem Shape.alias_values (q : Shape) (k : Nat → Nat) (j : Nat) :
    (q.probe k).ints (aliasSlot q.u j) = ↑(k j) ∧
    (q.probe k).ints (aliasSlot q.u j + 1) = ↑(q.stop j) := by
  simp only [probe,Chain.pick,aliasSlot,if_neg (show ¬q.u+5+2*j < q.u+1 by omega),
    if_neg (show ¬q.u+5+2*j < q.u+5 by omega),if_neg (show ¬q.u+5+2*j+1 < q.u+1 by omega),
    if_neg (show ¬q.u+5+2*j+1 < q.u+5 by omega),
    if_pos (show (q.u+5+2*j-(q.u+5)) % 2 = 0 by omega),
    if_neg (show (q.u+5+2*j+1-(q.u+5)) % 2 ≠ 0 by omega),
    show (q.u+5+2*j+1-(q.u+5))/2 = j by omega,
    show (q.u+5+2*j-(q.u+5))/2 = j by omega,and_self]

theorem Shape.begin_probe (b : q.Bounded) (input : q.Input k) :
    Holds (q.probe k) (q.prefix 0) := by
  apply prefix_iff.mpr
  refine ⟨⟨?_,?_,?_,?_⟩,?_,fun _ h => False.elim (by omega)⟩
  · intro j _
    rw [Nat.zero_add]
    exact array_zero _
  · intro j lt
    rw [q.index k lt]
    exact fit (Nat.lt_of_le_of_lt (input _ lt).2 (b.2.2 j (List.mem_range.mpr lt)).2.2.1)
  · simp [probe,Chain.pick,Word]
  · intro j lt
    rw [q.index k lt]
    exact ⟨Int.ofNat_le.mpr (input _ lt).1,Int.ofNat_le.mpr (input _ lt).2⟩
  unfold probe
  apply Forest.granted (s := start q.u)
  · simp
  · simp [start]; omega

theorem Shape.probed (b : q.Bounded) (good : Valid q.goals)
    (input : q.Input k) (le : j ≤ q.n) : Holds (q.probe k) (q.prefix j) := by
  induction j with
  | zero => exact begin_probe b input
  | succ j ih =>
    have ready := ih (by omega)
    obtain ⟨one,two⟩ := (valid_iff.mp good).1 j le |>
      fun h => And.intro (valid_cons.mp h).1 (valid_cons.mp (valid_cons.mp h).2).1
    obtain ⟨base,grant,prior⟩ := prefix_iff.mp ready
    refine prefix_iff.mpr ⟨base,grant,?_⟩
    intro i hi
    by_cases eq : i = j
    · subst i
      have low : (q.probe k).ints (q.idx j) ≤ ↑(q.stop j) := one _ ready
      have high : (q.stop j : Int) ≤ ↑((q.probe k).lists (q.root j)).length := two _ ready
      obtain ⟨a,c⟩ := q.alias_values k j
      apply Cross.bounds_iff.mpr
      rw [a,c,← q.index k le]
      exact ⟨⟨rfl,base.2.1 j le⟩,⟨rfl,fit (b.2.2 j (List.mem_range.mpr le)).2.2.2⟩,low,high⟩
    exact prior i (by omega)

theorem Shape.necessary (b : q.Bounded) (good : Valid q.goals) : q.Safe := by
  obtain ⟨_,pairs,pre⟩ := valid_iff.mp good
  constructor
  · intro j mem
    have cap : q.Input q.cap := fun i h => ⟨(b.2.2 i (List.mem_range.mpr h)).2.1,Nat.le_refl _⟩
    have full := probed b good cap (Nat.le_refl q.n)
    have lt := List.mem_range.mp mem
    have alias := (prefix_iff.mp full).2.2 j lt
    have low := (alias_iff alias).mp (pre j lt _ full)
    have high := (Cross.bounds_iff.mp alias).2.2.2
    rw [q.index _ lt] at low
    rw [(q.alias_values _ j).2,q.length] at high
    exact ⟨Int.ofNat_lt.mp low,Int.ofNat_le.mp high⟩
  rintro ⟨i,j⟩ pair
  obtain ⟨li,lj,_⟩ := pair_iff.mp pair
  have lo : q.Input q.lo := fun i h => ⟨Nat.le_refl _,(b.2.2 i (List.mem_range.mpr h)).2.1⟩
  have full := probed b good lo (Nat.le_refl q.n)
  have seen := (prefix_iff.mp full).2.2
  have strict (j : Nat) (lt : j < q.n) := (alias_iff (seen _ lt)).mp (pre j lt _ full)
  have formula := ArrayCall.numbered_holds pairs full _ (List.mem_map_of_mem pair)
  have apart := (sep_iff (seen _ li) (seen _ lj) (strict _ li) (strict _ lj)).mp formula
  rw [q.index _ li,q.index _ lj] at apart
  exact apart.imp Int.ofNat_le.mp Int.ofNat_le.mp

theorem Shape.valid_iff (b : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary b,sufficient b⟩

end Makoto.S1.ScatterMix
