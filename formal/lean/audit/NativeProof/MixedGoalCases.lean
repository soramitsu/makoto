import audit.NativeProof.MixedGoal

namespace NativeProof.MixedGoal.Cases
open MixedInteger MixedScalar DirectAffineGoal
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

-- Four declared positions, only two read. The claim reads position 3 first.
private def decls : Decls
  | 0 => some (3,.int)
  | 1 => some (0,.int)
  | _ => none

private def delta : MixedInteger.Expr := .bin .sub (.var 0) (.var 1)

private def claim (c : Int) : Formula :=
  .input (.comparison .ge (.bind 2 delta (.bin .add (.bin .mul (.lit 2) (.var 2)) (.lit c))) (.lit 0))

private def assumption : Formula :=
  .bind 4 (.input (.comparison .ge (.var 0) (.var 1))) (.localVar .prop 4)

def observe (c : Int) : Option (Nat × List (List (List Int)) × List Bool) := do
  let (w,rows) ← translate 4 64 decls (claim c) [assumption] .disabled
    ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 100
  return (w,rows.map (List.map (fun r => [r 0,r 1,r 2])),
    rows.map (fun b => Limbs.limbCertifies b (List.replicate b.length 1) w))

-- Replace the sort with its independently computed result after checking
-- which positions the source visitor allocated. This avoids reducing the
-- standard library's merge-sort implementation inside the kernel.
private def allocated (c : Int) := do
  let (mid,_) ← MixedScalar.run decls 64 (claim c) (BinderTrace.initial 4 64)
  let (out,_) ← premises decls 64 [assumption] mid
  return out.used

private def fixed (c : Int) : Option (Nat × List (List (List Int)) × List Bool) := do
  let (mid,i) ← MixedScalar.run decls 64 (claim c) (BinderTrace.initial 4 64)
  let (out,rs) ← premises decls 64 [assumption] mid
  let .complete rows := Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes) (.accepted i)
    (hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0))) .disabled
    ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 4 100 [2,1] | none
  return (2,rows.map (List.map (fun r => [r 0,r 1,r 2])),
    rows.map (fun b => Limbs.limbCertifies b (List.replicate b.length 1) 2))

private theorem fixture (c : Int) (order : allocated c = some [3,0]) : observe c = fixed c := by
  cases first : MixedScalar.run decls 64 (claim c) (BinderTrace.initial 4 64) with
  | none => simp [allocated,first] at order
  | some pair =>
    obtain ⟨mid,i⟩ := pair
    cases rest : premises decls 64 [assumption] mid with
    | none => simp [allocated,first,rest] at order
    | some pair =>
      obtain ⟨out,rs⟩ := pair
      have used : out.used = [3,0] := by simpa [allocated,first,rest] using order
      have cols : SparseGoal.projectedColumns out = [2,1] := by
        simp [SparseGoal.projectedColumns,StorageColumns.columns,SparseGoal.slots,used,
          List.zipIdx,List.mergeSort,StorageColumns.storedOrder]
      simp [observe,translate,fixed,first,rest,cols]
      cases Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.arena.nodes) (.accepted i)
        (hypotheses (fun _ => True) rs) (out.lengths.map (fun j => (j,0))) .disabled
        ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 4 100 [2,1] <;> rfl

theorem positive : observe 1 = some (2,[[[-1,0,0]]],[true]) := by
  rw [fixture _ (by decide +kernel)]
  decide +kernel

theorem negative : observe (-1) = some (2,[[[0,1,-1],[0,-1,1]]],[false]) := by
  rw [fixture _ (by decide +kernel)]
  decide +kernel

theorem counterexample :
    let rho := fun _ => (BinderRead.Source.num 7 : BinderRead.Source Unit)
    MixedScalar.source decls rho assumption = some true ∧
    MixedScalar.source decls rho (claim (-1)) = some false := by decide +kernel

end NativeProof.MixedGoal.Cases
