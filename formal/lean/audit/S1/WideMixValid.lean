import WideMixGoals
import MultiModels

/-! Realize the grant with the largest legal lower endpoint. Build
the prefix one range at a time, using only bounds already proved.
Preconditions at that valuation force all ranges to be nonempty. -/
namespace Makoto.S1.WideMix
open Projection
open Forest (size start)
open Multi (zeros fit array_zero)

variable {q : Shape} {j : Nat}

def Shape.probe (q : Shape) : Env :=
  Chain.pick {
    lists := fun r => zeros (size q.sizes r)
    ints := fun i =>
      if i = q.n then q.limit else if i < q.n+5 then 0 else
      let d := i-(q.n+5)
      if d % 2 = 0 then q.limit else q.stop (d/2)
  } (q.n+2)

theorem Shape.index (q : Shape) : q.probe.ints q.n = ↑q.limit := by
  simp [probe,Chain.pick]

theorem Shape.length (q : Shape) (j : Nat) : (q.probe.lists j).length = size q.sizes j :=
  List.length_replicate

theorem Shape.alias_values (q : Shape) (j : Nat) :
    q.probe.ints (aliasSlot q.n j) = ↑q.limit ∧
    q.probe.ints (aliasSlot q.n j + 1) = ↑(q.stop j) := by
  simp only [probe,Chain.pick,aliasSlot,if_neg (show q.n+5+2*j ≠ q.n by omega),
    if_neg (show ¬q.n+5+2*j < q.n+5 by omega),if_neg (show q.n+5+2*j+1 ≠ q.n by omega),
    if_neg (show ¬q.n+5+2*j+1 < q.n+5 by omega),
    if_pos (show (q.n+5+2*j-(q.n+5)) % 2 = 0 by omega),
    if_neg (show (q.n+5+2*j+1-(q.n+5)) % 2 ≠ 0 by omega),
    show (q.n+5+2*j+1-(q.n+5))/2 = j by omega,and_self]

theorem Shape.begin_probe (b : q.Bounded) : Holds q.probe (q.prefix 0) := by
  apply prefix_iff.mpr
  refine ⟨⟨?_,?_,?_,?_⟩,?_,fun _ h => False.elim (by omega)⟩
  · intro j _
    rw [Nat.zero_add]
    exact array_zero _
  · rw [show q.probe.ints q.sizes.length = _ from q.index]
    exact fit b.2.2.1
  · simp [probe,Chain.pick,Word,n]
  · exact Int.le_of_eq q.index
  unfold probe
  apply Forest.granted (s := start q.n)
  · simp
  · simp [start]; omega

theorem Shape.probed (b : q.Bounded) (good : Valid q.goals) (le : j ≤ q.n) :
    Holds q.probe (q.prefix j) := by
  induction j with
  | zero => exact begin_probe b
  | succ j ih =>
    have ready := ih (by omega)
    obtain ⟨one,two⟩ := (valid_iff.mp good).1 j le |>
      fun h => And.intro (valid_cons.mp h).1 (valid_cons.mp (valid_cons.mp h).2).1
    obtain ⟨base,grant,prior⟩ := prefix_iff.mp ready
    refine prefix_iff.mpr ⟨base,grant,?_⟩
    intro i hi
    by_cases eq : i = j
    · subst i
      have low : q.probe.ints q.n ≤ ↑(q.stop j) := one q.probe ready
      have high : (q.stop j : Int) ≤ ↑(q.probe.lists j).length := two q.probe ready
      obtain ⟨a,c⟩ := q.alias_values j
      apply Cross.bounds_iff.mpr
      rw [a,c]
      rw [q.index] at low
      exact ⟨⟨q.index.symm,fit b.2.2.1⟩,⟨rfl,fit (stop_small b j)⟩,low,high⟩
    exact prior i (by omega)

theorem Shape.necessary (b : q.Bounded) (good : Valid q.goals) : q.Safe := by
  intro j mem
  have full := probed b good (Nat.le_refl q.n)
  have lt := List.mem_range.mp mem
  have alias := (prefix_iff.mp full).2.2 j lt
  have low := (alias_iff alias).mp ((valid_iff.mp good).2 j lt q.probe full)
  have high := (Cross.bounds_iff.mp alias).2.2.2
  rw [q.index] at low
  rw [(q.alias_values j).2,q.length] at high
  exact ⟨Int.ofNat_lt.mp low,Int.ofNat_le.mp high⟩

theorem Shape.valid_iff (b : q.Bounded) : Valid q.goals ↔ q.Safe :=
  ⟨necessary b,sufficient⟩

end Makoto.S1.WideMix
