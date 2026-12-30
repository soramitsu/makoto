import HostTypedReadRelation

/-! A checked path yields an evaluation. At a guarded operation
    the skipped operand contributes no proof obligation. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {v : View}
    {x y : Image} {a b e : Spec} {w : IntTy} {t : Schema.Ty} {sp : Span}

theorem evaluated (ok : Safe p m v e) : ReadsAs p m v e (@mean m p v e) := by
  induction ok with
  | free plain => exact .atom plain
  | old _ ih => rw [mean]; exact .old ih
  | lift _ ih => rw [mean]; exact .lift ih
  | binary _ _ left right => rw [mean]; exact .binary left right
  | machine _ _ left right => rw [mean]; exact .machine left right
  | read _ _ item left right => exact .read left right item.1 item.2.2
  | @call v i xs t s _ ih =>
    rw [mean,many]
    exact .call (@mean m p v) ih
  | @ranged v i name lo hi a t s _ _ _ left right each =>
    rw [mean,spread]
    exact .ranged left right (fun n => @mean m p (v.bind i (.int n)) a) each
  | @option v i name a b t s place shape _ _ yes no =>
    change ReadsAs p m v (resultCase i name place a b t s)
      (@mean m p v (resultCase i name place a b t s))
    rcases shape with bad | ⟨n,ok⟩
    · rw [noneArm bad]
      exact .miss bad (no bad)
    · rw [someArm ok]
      exact .hit ok (yes n ok)

#print axioms evaluated
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
