import audit.NativeProof.SparseGoalColumns
import audit.NativeProof.SchedulerGoal

namespace NativeProof.ZeroPadding

abbrev storage := SparseGoal.storage

theorem read_words (xs : List Int) : (List.range' 1 xs.length).map (storage xs) = xs :=
  SparseGoal.original_columns xs

/-- A column beyond the used prefix reads zero both inside and outside the
represented vector's padding. Column zero is reserved for the constant. -/
theorem beyond_padding (base : List Int) (extra j : Nat) (past : base.length < j) :
    storage (base ++ List.replicate extra 0) j = 0 := by
  unfold storage SparseGoal.storage
  rw [List.getElem?_append_right (show base.length ≤ j-1 by omega)]
  simp [List.getElem?_replicate]
  split <;> rfl

private theorem commute_total (r v : Row) (cols : List Nat) :
    Prefix.total r v cols = Prefix.total v r cols := by
  unfold Prefix.total
  have swapped : (fun c => r c * v c) = (fun c => v c * r c) := funext fun _ => Int.mul_comm _ _
  rw [swapped]

private theorem dense (r v : Row) (start n : Nat) :
    dot r start ((List.range' start n).map v) = Prefix.total r v (List.range' start n) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [List.range'_succ,dot,Prefix.total,ih]

theorem projected_value (r v : Row) (n : Nat) (keep : Nat → Bool) (cols : List Nat)
    (order : cols.Perm ((List.range' 1 n).filter keep))
    (zeros : ∀ c ∈ List.range' 1 n, keep c = false → v c = 0) :
    value (TranslateRoots.projected cols r) (cols.map v) = value r ((List.range' 1 n).map v) := by
  rw [TranslateRoots.projected,Prefix.serialize_value,value,dense,
    Prefix.permuted_value r v _ _ order, commute_total r v,
    Prefix.omitted_zeros v r keep _ zeros, commute_total v r]

end NativeProof.ZeroPadding

namespace NativeProof.Scheduler
open TranslateRoots

/-- Payloads can assign zero to all unreferenced storage coordinates. For this
valuation, arbitrary original row coefficients give the same projected total. -/
theorem checked_padded (g : Graph) (claim : Result) (p : Prop) (hs : List Hyp)
    (ls : List (Nat × Nat)) (cuts : Cuts) (h : Hints) (n fuel : Nat)
    (cols : List Nat) (keep : Nat → Bool) (storage : Row) (m : Nat → Bool) (rows : Branches)
    (goodGraph : ScalarNodes.valid (fun r => decide (0 ≤ value r ((List.range' 1 n).map storage))) m g)
    (formula : ClaimMeans m p claim) (typed : ∀ h ∈ hs, HypMeans m h) (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, m l.1 = decide (0 ≤ (l.2 : Int)))
    (order : cols.Perm ((List.range' 1 n).filter keep))
    (zeros : ∀ j ∈ List.range' 1 n, keep j = false → storage j = 0)
    (done : lower g claim hs ls cuts h n fuel cols = .complete rows)
    (refuted : Refutes (cols.map storage) rows) : p := by
  apply Classical.byContradiction
  intro missing
  cases built : assemble claim hs ls with
  | none => simp [lower,built] at done
  | some roots =>
    cases ran : beginRun g roots cuts h n fuel with
    | rejected | unfinished => simp [lower,built,ran] at done
    | complete raw =>
      simp [lower,built,ran] at done
      subst rows
      have actualRoots := counterexample_roots m p claim hs ls roots built formula missing typed hold lengths
      obtain ⟨b,mb,passes⟩ := from_roots g roots cuts h n fuel m _ goodGraph actualRoots raw ran
      have nonempty : raw.isEmpty = false := by cases raw <;> simp_all
      apply refuted (b.map (projected cols))
      · simp only [finish,nonempty,Bool.false_eq_true,↓reduceIte]
        exact List.mem_map.mpr ⟨b,mb,rfl⟩
      · intro r hr
        obtain ⟨old,inside,rfl⟩ := List.mem_map.mp hr
        rw [ZeroPadding.projected_value old storage n keep cols order zeros]
        exact passes old inside

end NativeProof.Scheduler
