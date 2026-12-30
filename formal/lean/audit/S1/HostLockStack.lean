import HostScheduleReplay

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

/-- The lock stack contains each held payload exactly once. Fresh
    allocation cannot overwrite a held payload or a live cell. -/
structure Inv (h : Cells.Store V) (xs : List Nat) (n : Nat) : Prop where
  fresh : ∀ j, n ≤ j → h j = none
  held : ∀ j, h j = some none ↔ j ∈ xs
  unique : xs.Nodup

abbrev Good (s : Pool V) := Inv s.cells s.locks s.newCell

theorem allocate (ok : Inv h xs n) (v : V) :
    Inv (Cells.write h n (some (some v))) xs (n+1) := by
  refine ⟨?_,?_,ok.unique⟩
  · intro j le
    rw [Cells.write,if_neg (by omega),ok.fresh j (by omega)]
  · intro j
    rw [← ok.held,Cells.write]
    split
    · subst j
      simp [ok.fresh _ (Nat.le_refl n)]
    · rfl

theorem update (ok : Inv h xs n) (has : h i = some (some v))
    (w : Option (Option V)) (free : w ≠ some none) :
    Inv (Cells.write h i w) xs n := by
  refine ⟨?_,?_,ok.unique⟩
  · intro j le
    have far : j ≠ i := by rintro rfl; rw [ok.fresh j le] at has; contradiction
    rw [Cells.write,if_neg far,ok.fresh j le]
  · intro j
    rw [← ok.held,Cells.write]
    split
    · subst j; simp [free,has]
    · rfl

theorem acquire (ok : Inv h xs n) (got : Cells.lock h i = some (v,k)) :
    Inv k (i::xs) n := by
  unfold Cells.lock at got
  split at got <;> try contradiction
  rename_i val has
  cases got
  refine ⟨?_,?_,List.nodup_cons.mpr ⟨?_,ok.unique⟩⟩
  · intro j le
    have far : j ≠ i := by rintro rfl; rw [ok.fresh j le] at has; contradiction
    rw [Cells.write,if_neg far,ok.fresh j le]
  · intro j
    by_cases eq : j = i <;> simp [Cells.write,eq,ok.held]
  · rw [← ok.held,has]
    simp

theorem release (ok : Inv h (i::xs) n) (v : V) :
    ∃ k, Cells.unlock h i v = some k ∧ Inv k xs n := by
  have has := (ok.held i).mpr (by simp)
  obtain ⟨absent,tail⟩ := List.nodup_cons.mp ok.unique
  refine ⟨Cells.write h i (some (some v)),by simp [Cells.unlock,has],?_,?_,tail⟩
  · intro j le
    have far : j ≠ i := by rintro rfl; rw [ok.fresh j le] at has; contradiction
    rw [Cells.write,if_neg far,ok.fresh j le]
  · intro j
    by_cases eq : j = i <;> simp [Cells.write,eq,absent,ok.held]

#print axioms allocate
#print axioms update
#print axioms acquire
#print axioms release
end Makoto.S1.Cooperative.Network.Registry.LockStack
