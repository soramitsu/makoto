import HostTypedReadRelation

/-! A checked lookup cannot be replaced by a fabricated result,
    even under a bounded quantifier or as a function argument. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {v : View}
    {x y : Image} {a b e : Spec} {w : IntTy} {t : Schema.Ty} {sp : Span}

theorem gatedResult {op : SpecBinOp} {q : Bool} {z : Image}
    (whenUsed : (gated op = true → x.yes) → y = z) :
    meanBinary op q x y = meanBinary op q x z := by
  by_cases visit : gated op = true → x.yes
  · rw [whenUsed visit]
  have tag : gated op = true := by
    apply Classical.byContradiction
    intro off
    exact visit fun g => (off g).elim
  have no : ¬x.yes := fun h => visit (fun _ => h)
  simp only [gated,decide_eq_true_eq] at tag
  rcases tag with rfl|rfl <;> simp [meanBinary,no]

theorem agrees (ok : ReadsAs p m v e x) : x = @mean m p v e := by
  induction ok with
  | atom plain => rfl
  | old _ ih => rw [mean,ih]
  | lift _ ih => rw [mean,ih]
  | binary _ _ left right =>
    rw [mean,← left]
    exact gatedResult right
  | machine _ _ left right => rw [mean,left,right]
  | read _ _ lo hit left right =>
    rw [mean,nth,←left,←right,if_pos lo,hit,Option.getD_some]
  | call vals _ ih =>
    rw [mean,many,← List.map_congr_left ih]
    rfl
  | ranged _ _ vals _ left right each =>
    rw [mean,spread,←left,←right]
    congr 1
    apply propext
    exact forall_congr' fun n => forall_congr' fun l => forall_congr' fun h => by
      rw [spread,each n l h]
  | hit found _ ih => rw [someArm found,ih]
  | miss empty _ ih => rw [noneArm empty,ih]

theorem determined (one : ReadsAs p m v e x) (two : ReadsAs p m v e y) : x = y :=
  (agrees one).trans (agrees two).symm

theorem realIndex (ok : ReadsAs p m v ⟨.SeqIndex a b,t,sp⟩ x) :
    let i := (@mean m p v b).num
    let xs := (@mean m p v a).children
    0 ≤ i ∧ i < xs.length ∧ xs[i.toNat]? = some x := by
  cases ok with
  | atom plain => contradiction
  | read base index lo hit =>
    rw [←agrees base,←agrees index]
    have inside := List.getElem?_eq_some_iff.mp hit
    obtain ⟨len,_⟩ := inside
    exact ⟨lo,by omega,hit⟩

theorem missing {v : View} (bad : (@mean m p v b).num < 0 ∨
    (@mean m p v a).children.length ≤ (@mean m p v b).num) :
    ¬∃ z, ReadsAs p m v ⟨.SeqIndex a b,t,sp⟩ z := by
  rintro ⟨_,proof⟩
  obtain ⟨lo,hi,_⟩ := realIndex proof
  omega

#print axioms realIndex
#print axioms missing
#print axioms gatedResult
#print axioms agrees
#print axioms determined
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
