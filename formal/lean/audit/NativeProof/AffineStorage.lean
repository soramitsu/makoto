import audit.NativeProof.AffineAtom
import audit.NativeProof.SchedulerStorage

namespace NativeProof.AffineAtom
open ScalarNodes ScalarConstruction StructuralIntern StorageColumns Scheduler

private theorem row_map (f : Int → Int) (zero : f 0 = 0) (a : List Int) :
    Prefix.rowOf (a.map f) = fun j => f (Prefix.rowOf a j) := by
  funext j
  simp only [Prefix.rowOf, List.getElem?_map]
  cases a[j]? <;> simp [zero]

private theorem quotient_row (c : Int) (a : List Int) :
    Prefix.rowOf (c / (Lean.Omega.IntList.gcd a : Int) ::
      a.map (fun x => x.tdiv (Lean.Omega.IntList.gcd a : Int))) =
    fun j => Prefix.rowOf (c::a) j / (Lean.Omega.IntList.gcd a : Int) := by
  let d : Int := Lean.Omega.IntList.gcd a
  have eqn : a.map (fun x => x.tdiv d) = a.map (fun x => x / d) := by
    apply List.map_congr_left
    intro x hx
    exact Int.tdiv_eq_ediv_of_dvd (Lean.Omega.IntList.gcd_dvd a hx)
  change Prefix.rowOf (c/d :: a.map (fun x => x.tdiv d)) = _
  rw [eqn]
  exact row_map (fun x => x/d) (Int.zero_ediv _) (c::a)

theorem reduce_built (used : Nat) (c : Int) (a : List Int)
    (original : Built used (Prefix.rowOf (c::a))) :
    Built used (Prefix.rowOf (reduce c a)) := by
  simp only [reduce,scan_exact,Nat.gcd_zero_left]
  split
  · exact original
  · split
    · rw [quotient_row]
      exact original.reduce _
    · rw [row_map signQuotient (by decide)]
      exact original.minimum

/-- An atom introduced by this visit is already a valid stored row for the
scheduler. A cache hit or constant fold leaves every previous row intact. -/
theorem insert_rows (s : Arena (List Int)) (wf : WellFormed s) (used : Nat)
    (prior : AtomRows used (StructuralProjection.graphMap Prefix.rowOf s.nodes))
    (c : Int) (a : List Int) (orig : Built used (Prefix.rowOf (c::a))) :
    AtomRows used (StructuralProjection.graphMap Prefix.rowOf (insert s (request c a)).1.nodes) := by
  have ready : InRange s.nodes (request c a) := by
    unfold request
    split <;> simp [InRange, refs]
  have add := finite_row_add s wf (request c a) ready
  have newRow : ∀ r, StructuralProjection.nodeMap Prefix.rowOf (request c a) = .atom r → Built used r := by
    intro r found
    unfold request at found
    split at found
    · contradiction
    · injection found with eqn
      exact eqn ▸ reduce_built used c a orig
  have choice : choose (StructuralProjection.graphMap Prefix.rowOf s.nodes)
    (StructuralProjection.nodeMap Prefix.rowOf (request c a)) =
    .node (StructuralProjection.nodeMap Prefix.rowOf (request c a)) := by
    unfold request
    split <;> rfl
  unfold ScalarConstruction.Add at add
  rw [choice] at add
  generalize StructuralProjection.graphMap Prefix.rowOf s.nodes = g at add prior
  generalize StructuralProjection.graphMap Prefix.rowOf (insert s (request c a)).1.nodes = out at add ⊢
  generalize (insert s (request c a)).2 = id at add
  cases add with
  | hit => exact prior
  | fresh =>
    intro i r seen
    by_cases h : i < g.length
    · rw [List.getElem?_append_left h] at seen
      exact prior i r seen
    · rw [List.getElem?_append_right (by omega)] at seen
      cases k : i - g.length with
      | zero => exact newRow r (by simpa [k] using seen)
      | succ j => simp [k] at seen

end NativeProof.AffineAtom
