import audit.NativeProof.DirectAffineGoal
import audit.NativeProof.DirectFormulaRaw

namespace NativeProof.DirectAffineGoal
open DirectFormula RawGround StructuralIntern

/-- Interpret each raw logical input at its declared sort using its
associated affine test. Undeclared inputs remain unbound. -/
def valuation (tags : Nat → Option SortTag) (table : Table) (xs : List Int) : Env :=
  fun i => (tags i).map (fun tag => ofSort tag (env table xs tag i))

private theorem typed_premises (tags : Nat → Option SortTag) (f : Nat)
    (table : Table) (xs : List Int) (raw : List Raw) (ps : List (Term .prop))
    (translated : raw.mapM (reify tags f .prop) = some ps)
    (hold : ∀ h ∈ raw, original f h (valuation tags table xs) = some (.p true)) :
    ∀ p ∈ ps, source (env table xs) p = true := by
  induction raw generalizing ps with
  | nil => cases translated; simp
  | cons p rawTail ih =>
    rw [List.mapM_cons] at translated
    cases hp : reify tags f .prop p with
    | none => simp [hp] at translated
    | some t =>
      cases ts : rawTail.mapM (reify tags f .prop) with
      | none => simp [hp,ts] at translated
      | some tail =>
        simp [hp,ts] at translated
        subst_vars
        intro expr member
        rcases List.mem_cons.mp member with rfl | rest
        · have ok := reified_source tags (env table xs) (valuation tags table xs)
            (fun i tag found => by simp [valuation,found]) f .prop p _ hp
          have same := hold p (by simp)
          rw [ok] at same
          simpa [ofSort] using same
        · exact ih tail ts (fun h hh => hold h (List.mem_cons_of_mem p hh)) expr rest

/-- Successful raw reification, visitors, root scheduling and fixed-Core
replay imply truth for every assignment of the original affine inputs. -/
theorem raw_checked (tags : Nat → Option SortTag) (table : Table) (f : Nat) (raw : Raw)
    (rawHyps : List Raw) (claim : Term .prop) (ps : List (Term .prop))
    (parsed : reify tags f .prop raw = some claim)
    (parsedHyps : rawHyps.mapM (reify tags f .prop) = some ps)
    (width fuel : Nat) (cols : List Nat) (order : cols.Perm (List.range' 1 width))
    (cuts : Scheduler.Cuts) (hints : Scheduler.Hints)
    (mid out : State) (i : Nat) (roots : List Premise) (rows : Branches)
    (first : DirectFormula.lower (read table) claim (empty _) = some (mid,i))
    (rest : premises table ps mid = some (out,roots))
    (done : Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.nodes) (.accepted i)
      (idsOnly roots) [] cuts hints width fuel cols = .complete rows)
    (kernel : Kernel) (evidence : Accepted kernel cols.length rows) (storage : Row)
    (hold : ∀ h ∈ rawHyps, original f h (valuation tags table ((List.range' 1 width).map storage)) =
      some (.p true)) :
    original f raw (valuation tags table ((List.range' 1 width).map storage)) = some (.p true) := by
  let xs := (List.range' 1 width).map storage
  have typed := typed_premises tags f table xs rawHyps ps parsedHyps hold
  have trueClaim := checked table claim ps width fuel storage cols order cuts hints mid out i roots rows
    first rest typed done kernel evidence
  have lookup := fun i tag (found : tags i = some tag) =>
    (show valuation tags table xs i = some (ofSort tag (env table xs tag i)) from by simp [valuation,found])
  have result := reified_source tags (env table xs) (valuation tags table xs) lookup f .prop raw claim parsed
  rw [show source (env table xs) claim = true from trueClaim] at result
  exact result

end NativeProof.DirectAffineGoal
