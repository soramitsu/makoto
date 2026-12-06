import audit.NativeProof.DirectAffineGoal
import audit.NativeProof.StorageColumns

namespace NativeProof.ScopedColumns
open TranslateRoots

/-- The Rust BTreeMap emits entries in declaration order. The stored column
is the one-based position at which that declaration was first read. -/
def columns (used : List Nat) : List Nat := StorageColumns.columns (used.zipIdx 1)

theorem column_order (used : List Nat) : (columns used).Perm (List.range' 1 used.length) := by
  have dense : StorageColumns.dense (used.zipIdx 1) := by
    simp [StorageColumns.dense,List.zipIdx_map_snd]
  simpa [columns] using StorageColumns.emitted_order _ dense

def coordinate (xs : List Int) (i : Nat) : Int := xs[i-1]?.getD 0

private theorem coordinates (xs : List Int) :
    (List.range' 1 xs.length).map (coordinate xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp [coordinate,List.getElem_range',right,Nat.add_comm]

/-- Assign the encountered inputs their source values. Unused reserve cells
have value zero under this assignment, even if the allocation cap is larger
than the number of reads. The projected rows need only the encountered cells. -/
theorem row_value (used : List Nat) (xs : List Int) (size : xs.length = used.length) (r : Row) :
    value (projected (columns used) r) ((columns used).map (coordinate xs)) = value r xs := by
  have perm : (columns used).Perm ((List.range' 1 xs.length).filter (fun _ => true)) := by
    rw [List.filter_eq_self.mpr (by intro _ _; rfl),size]
    exact column_order used
  have eq := compact_value r (coordinate xs) xs.length (fun _ => true) (columns used) perm (by simp)
  simpa only [coordinates] using eq

/-- Scheduler budgets and storage capacity retain their actual values.
The semantic assignment only needs one word per encountered declaration. -/
theorem checked (used : List Nat) (xs : List Int) (size : xs.length = used.length)
    (g : Scheduler.Graph) (claim : Result) (p : Prop) (hs : List Hyp) (ls : List (Nat × Nat))
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (capacity fuel : Nat) (m : Nat → Bool)
    (rows : Branches) (valid : ScalarNodes.valid (fun r => decide (0 ≤ value r xs)) m g)
    (root : ClaimMeans m p claim) (hyps : ∀ h ∈ hs, HypMeans m h) (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, m l.1 = decide (0 ≤ (l.2 : Int)))
    (done : Scheduler.lower g claim hs ls cuts hints capacity fuel (columns used) = .complete rows)
    (kernel : DirectAffineGoal.Kernel)
    (accepted : DirectAffineGoal.Accepted kernel (columns used).length rows) : p := by
  apply Classical.byContradiction
  intro falseClaim
  cases got : assemble claim hs ls with
  | none => simp [Scheduler.lower,got] at done
  | some required =>
    cases ran : Scheduler.beginRun g required cuts hints capacity fuel with
    | rejected | unfinished => simp [Scheduler.lower,got,ran] at done
    | complete raw =>
      have facts := counterexample_roots m p claim hs ls required got root falseClaim hyps hold lengths
      obtain ⟨b, inside, passes⟩ := Scheduler.from_roots g required cuts hints capacity fuel m xs valid facts raw ran
      have nonempty : raw.isEmpty = false := by cases raw <;> simp_all
      simp [Scheduler.lower,got,ran] at done
      subst rows
      apply DirectAffineGoal.accepted_refutes kernel ((columns used).map (coordinate xs)) _
        (by simpa only [List.length_map] using accepted) (b.map (projected (columns used)))
      · simp only [finish,nonempty,Bool.false_eq_true,↓reduceIte]
        exact List.mem_map.mpr ⟨b,inside,rfl⟩
      · intro r member
        obtain ⟨rawRow,found,rfl⟩ := List.mem_map.mp member
        rw [row_value used xs size rawRow]
        exact passes rawRow found

example : columns [8, 2] = [2, 1] := by cbv

end NativeProof.ScopedColumns
