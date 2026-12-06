import audit.NativeProof.SparseGoal

namespace NativeProof.SparseGoal.Cases
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open BinderRead BinderTrace DirectAffineGoal TranslateRoots

private def bound : TracedSequenceEquality.Decls
  | 3 => some (3,.int)
  | 8 => some (0,.list 7)
  | _ => none

private def testTable (strong : Bool) : Table := fun _ i =>
  if i = 0 then some ⟨if strong then -2 else -1, [1,0,0,0],by
    cases strong <;> simp [AffineAtom.inWord]⟩
  else some ⟨-1,[1,-1,0,0],by simp [AffineAtom.inWord]⟩

private def claimEvents (strong : Bool) : List Request :=
  [.lookup 3 (fun _ => none), .node (AffineAtom.request (if strong then -2 else -1) [1,0,0,0])]

private def omittedSource (items : List Int) (coordinates : List Int) : Prop :=
  Makoto.Seq.len items ≤ coordinates[0]?.getD 0 ∧ Makoto.Seq.get items 0 = 0

private def ps : List Visit := [
  ⟨[.lookup 8 (fun _ => none),.node (AffineAtom.request 0 [1,-1,0,0])], .omitted (omittedSource [])⟩,
  ⟨[.node (AffineAtom.request (-1) [1,-1,0,0])], .supported (.var .prop 1) 3⟩ ]

private structure Observation where
  order : List Nat
  lengths : List Nat
  pending : Roots
  sources : Bool
  rows : List (List (List Int))
  certifies : List Bool
  witnessPasses : Bool
  deriving Repr, DecidableEq

private def observe (strong : Bool) (order : BinderRead.State → List Nat) : Option Observation := do
  let table := testTable strong
  let s ← start 4 4 bound (claimEvents strong) ps
  let cols := order s
  let ids := ps.map (fun v => SparseGoal.ids v.outcome)
  let roots ← assemble (.accepted 0) ids (lengthRoots s)
  let validity := rootOK s table (.var .prop 0) 0 &&
    ps.all (fun v => returned s table v.outcome) && supported s.used.length s.arena.nodes
  let answer := Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf s.arena.nodes) (.accepted 0)
    ids (lengthRoots s) .disabled ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 4 100 cols
  let .complete rows := answer | none
  return ⟨cols,s.lengths,roots,validity,rows.map (List.map (fun r => [r 0,r 1,r 2])),
    rows.map (fun b => Limbs.limbCertifies b (List.replicate b.length 1) 2),
    rows.any (fun b => b.all (fun r => decide (0 ≤ value r [0,1])))⟩

private def check (strong : Bool) := observe strong projectedColumns

private theorem fixture_order (strong : Bool) :
    check strong = observe strong (fun _ => [2,1]) := by
  have layout : (start 4 4 bound (claimEvents strong) ps).map BinderRead.State.used = some [3,0] := by
    cases strong <;> decide +kernel
  unfold check observe
  cases found : start 4 4 bound (claimEvents strong) ps with
  | none => simp
  | some s =>
    have order : s.used = [3,0] := by simpa [found] using layout
    have cols : projectedColumns s = [2,1] := by
      simp [projectedColumns,StorageColumns.columns, slots,order,List.zipIdx,
        List.mergeSort,StorageColumns.storedOrder]
    simp [cols]

/-- The claim visits n before the list. A failed content read omits its
premise but keeps the independently true length gate. The branch is written
in declaration order (length,n) rather than encounter order (n,length). -/
theorem retained_length :
    check false = some ⟨[2,1],[1],[(3,true),(1,true),(0,false)],true,
      [[[0,0,-1],[0,1,0],[-1,-1,1]]],[true],false⟩ := by
  rw [fixture_order]
  decide +kernel

/-- With n=1 and the list empty, the stronger claim n≥2 is false under
the same premises. Its actual branch accepts this counterexample. -/
theorem strong_claim_fails :
    check true = some ⟨[2,1],[1],[(3,true),(1,true),(0,false)],true,
      [[[1,0,-1],[0,1,0],[-1,-1,1]]],[false],true⟩ := by
  rw [fixture_order]
  decide +kernel

theorem source_counterexample :
    omittedSource [] [1,0,0,0] ∧ (1 : Int) ≥ Makoto.Seq.len ([] : List Int) + 1 ∧ ¬ (1 : Int) ≥ 2 := by
  unfold omittedSource
  decide

theorem malformed_refused :
    start 4 4 bound (claimEvents false) (ps ++ [⟨[],.invalid⟩]) = none := by
  have bad : ∃ v ∈ ps ++ [⟨[],.invalid⟩], v.outcome = .invalid := ⟨⟨[],.invalid⟩, by simp, rfl⟩
  simp [start, invalid_refused _ bad]

theorem wrongly_bound_root :
    (start 4 4 bound (claimEvents false) ps).map
      (fun s => rootOK s (testTable false) (.var .prop 0) 3) = some false := by decide +kernel

theorem unallocated_read_refused :
    supported 2 [.atom [0,0,0,1,0]] = false := by decide

end NativeProof.SparseGoal.Cases
