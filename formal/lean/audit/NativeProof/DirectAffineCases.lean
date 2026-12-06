import audit.NativeProof.DirectAffineGoal

namespace NativeProof.DirectAffineGoal.Cases
open DirectFormula StructuralIntern
private def facts (c : Int) (bounded : AffineAtom.inWord c) : Table := fun _ i =>
  if i = 0 then some ⟨0,[1],by simp [AffineAtom.inWord]⟩
  else some ⟨c,[2], by
    intro x inRow
    rcases List.mem_cons.mp inRow with rfl | member
    · exact bounded
    · rw [List.mem_singleton.mp member]; simp [AffineAtom.inWord]⟩

private def test (c : Int) (h : AffineAtom.inWord c) : Scheduler.Answer := Id.run do
  let t := facts c h
  let some (mid,id) := DirectFormula.lower (read t) (.var .prop 1) (empty _) | return .rejected .invalid
  let some (out,rs) := premises t [.var .prop 0] mid | return .rejected .invalid
  return Scheduler.lower (StructuralProjection.graphMap Prefix.rowOf out.nodes) (.accepted id)
    (idsOnly rs) [] .disabled ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 1 100 [1]

-- x ≥ 0 implies 2x + 1 ≥ 0. Reversing the constant admits x = 0.
private def observe : Scheduler.Answer → Option (List (List (List Int)) × List Bool)
  | .complete bs => some (bs.map (List.map (fun r => [r 0,r 1])),
    bs.map (fun b => Limbs.limbCertifies b (List.replicate b.length 1) 1))
  | _ => none

private theorem constructor (c : Int) (a : List Int) : AffineAtom.request c a =
    (if a.all (· == 0) then .literal (decide (0 ≤ c)) else
      .atom (let d := Lean.Omega.IntList.gcd a;
        if d ≤ 1 then c :: a else if d < 2^127 then
          c / (d : Int) :: a.map (fun x => x.tdiv (d : Int)) else (c::a).map AffineAtom.signQuotient)) := by
  simp [AffineAtom.request,AffineAtom.reduce,AffineAtom.scan_exact]

theorem positive : observe (test 1 (by simp [AffineAtom.inWord])) =
    some ([[[-1,0]]],[true]) := by
  simp only [test,DirectFormula.lower,premises,read,facts,constructor]
  decide

theorem negative : observe (test (-1) (by simp [AffineAtom.inWord])) =
    some ([[[0,-1],[0,1]]],[false]) := by
  simp only [test,DirectFormula.lower,premises,read,facts,constructor]
  decide

end NativeProof.DirectAffineGoal.Cases
