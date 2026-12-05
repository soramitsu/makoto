import audit.NativeProof.Scheduler
import audit.NativeProof.TranslateTerminal

namespace NativeProof.Scheduler
open TranslateRoots

/-- Execute the root assembly, initialized scheduler, and serialization.
Failures and incomplete observations carry no accepting branch list. -/
def lower (g : Graph) (claim : Result) (hs : List Hyp) (ls : List (Nat × Nat)) (cuts : Cuts)
    (h : Hints) (width fuel : Nat) (cols : List Nat) : Answer :=
  match assemble claim hs ls with
  | none => .rejected .invalid
  | some roots => match beginRun g roots cuts h width fuel with
    | .complete rs => .complete (finish cols rs)
    | .rejected why => .rejected why
    | .unfinished => .unfinished

/-- A counterexample to any source claim gives a terminal matrix on which
the emitted Makoto weight check must fail. No supplied plan or external list
of semantic worklist operations is required. -/
theorem checked_goal (g : Graph) (claim : Result) (p : Prop) (hs : List Hyp)
    (ls : List (Nat × Nat)) (cuts : Cuts) (h : Hints) (n fuel : Nat)
    (cols : List Nat) (keep : Nat → Bool) (storage : Row) (m : Nat → Bool) (rows : Branches)
    (goodGraph : ScalarNodes.valid (fun r => decide (0 ≤ value r ((List.range' 1 n).map storage))) m g)
    (formula : ClaimMeans m p claim) (typed : ∀ h ∈ hs, HypMeans m h) (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, m l.1 = decide (0 ≤ (l.2 : Int)))
    (order : cols.Perm ((List.range' 1 n).filter keep))
    (zeros : ∀ roots raw, assemble claim hs ls = some roots →
      beginRun g roots cuts h n fuel = .complete raw →
      ∀ b ∈ raw, ∀ r ∈ b, ∀ j ∈ List.range' 1 n, keep j = false → r j = 0)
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
        rw [compact_value old storage n keep cols order (zeros roots raw built ran b mb old inside)]
        exact passes old inside

end NativeProof.Scheduler
