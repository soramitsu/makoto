import audit.NativeProof.MatrixLoops
import audit.NativeProof.MatrixUpdate

namespace NativeProof.MatrixRows
open CoreExec MatrixWire
open Comparison (Scratch)
open MatrixFold (Bucket)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def frame (m : Input) (r c : Nat) (s : Bucket) (st : Scratch) :=
  MatrixRead.frame m r c (Addition.normalized s.pos) (Addition.normalized s.neg) s.a s.b s.wide st

theorem step (p : Nat → Option Fn) (pid aid fuel : Nat) (fn : p pid=some (Product.compiled aid))
    (adder : p aid=some Addition.compiled) {m : Input} (z : Cursor m) (s : Bucket) (st : Scratch)
    (tail : List Stmt) (range : MatrixUpdate.bounded s (MatrixRead.row z)) (old : MatrixUpdate.consistent s)
    (ok : Matrix.result p (fuel+400) (frame m (MatrixRead.row z) (MatrixRead.col z) s st) (Matrix.rowLoop pid :: tail) = some (.flag true)) :
    let r := MatrixRead.row z
    let c := MatrixRead.col z
    ∃ f t st', fuel+320 ≤ f ∧ f < fuel+400 ∧ MatrixUpdate.bounded t (r+1) ∧
      MatrixFold.transition m r c s t ∧ MatrixUpdate.consistent t ∧
      Matrix.result p f (frame m (r+1) c t st') (Matrix.rowLoop pid :: tail) = some (.flag true) := by
  dsimp only
  let r := MatrixRead.row z
  let c := MatrixRead.col z
  let w := weight m r
  let sg := field m r c 0
  let l := field m r c 1
  let h := field m r c 2
  unfold frame at ok
  rw [MatrixRead.read_weight p pid (fuel+394)] at ok
  cases bit : (Val.word (weight m (MatrixRead.row z)) != Val.word 0) with
  | false =>
    rw [bit,MatrixRead.skip_weight p pid (fuel+393),MatrixLoops.advance_row p (fuel+390) z] at ok
    have zero : weight m (MatrixRead.row z) = 0 := by simpa [bne] using bit
    exact ⟨_,s,_,by omega,by omega,MatrixUpdate.nextBound range,MatrixFold.skip_zero _ _ _ _ zero,old,ok⟩
  | true =>
    rw [bit,MatrixRead.read_fields p pid (fuel+381) z] at ok
    cases bad : MatrixRead.badSign (field m (MatrixRead.row z) (MatrixRead.col z) 0) with
    | true =>
      rw [bad,show Matrix.checkSign ++ Matrix.classify ++ Matrix.addRow pid ++
          (Matrix.nextRow ++ Matrix.rowLoop pid :: tail) =
        Matrix.checkSign ++ (Matrix.classify ++ Matrix.addRow pid ++
          (Matrix.nextRow ++ Matrix.rowLoop pid :: tail)) by rfl,
        MatrixRead.check_sign p (fuel+379)] at ok
      simp at ok
    | false =>
      rw [bad,show Matrix.checkSign ++ Matrix.classify ++ Matrix.addRow pid ++
          (Matrix.nextRow ++ Matrix.rowLoop pid :: tail) =
        Matrix.checkSign ++ (Matrix.classify ++ Matrix.addRow pid ++
          (Matrix.nextRow ++ Matrix.rowLoop pid :: tail)) by rfl,
        MatrixRead.check_sign p (fuel+379)] at ok
      simp only [Bool.false_eq_true,↓reduceIte] at ok
      rw [MatrixClassify.rebind z] at ok
      have nz : weight m (MatrixRead.row z) ≠ 0 := by simpa [bne] using bit
      have validSign : sg≤1 := by simpa [MatrixRead.badSign,sg,r,c] using bad
      obtain ⟨f,t,ts,lower,upper,bound,change,memory,survive⟩ :=
        MatrixUpdate.select p pid aid (fuel+40) fn adder z s _ (Matrix.nextRow ++ Matrix.rowLoop pid :: tail) range validSign nz ok
      rw [show f=f-3+3 by omega, MatrixLoops.advance_row _ _ z] at survive
      exact ⟨_,t,_,by omega, by omega,bound,change,MatrixUpdate.preserve memory old,survive⟩

/-- For all rows remaining in a column a successful run establishes
the signed subtotal relation and preserves the actual continuation. -/
theorem all_rows (p : Nat → Option Fn) (pid aid : Nat) (fn : p pid=some (Product.compiled aid))
    (adder : p aid=some Addition.compiled) (m : Input) (c r n : Nat) (hc : c<columns m)
    (left : r+n=rows m) (s : Bucket) (st : Scratch) (tail : List Stmt) (fuel : Nat)
    (enough : 400+80*n ≤ fuel) (range : MatrixUpdate.bounded s r) (old : MatrixUpdate.consistent s)
    (ok : Matrix.result p fuel (frame m r c s st) (Matrix.rowLoop pid :: tail) = some (.flag true)) :
    ∃ f t ts, fuel ≤ f+80*n+3 ∧ f≤fuel ∧ MatrixUpdate.bounded t (rows m) ∧ MatrixFold.RunRows m c r n s t ∧ MatrixUpdate.consistent t ∧
      Matrix.result p f (frame m (rows m) c t ts) tail = some (.flag true) := by
  induction n generalizing r s st fuel with
  | zero =>
    have done : r=rows m := by omega
    subst r
    unfold frame at ok
    rw [show fuel=fuel-3+3 by omega, MatrixLoops.rows_done] at ok
    exact ⟨_,s,_,by omega,by omega,range,.done _ _,old,ok⟩
  | succ n ih =>
    let z : Cursor m := ⟨r,c,by omega,hc⟩
    rw [show fuel=fuel-400+400 by omega] at ok
    obtain ⟨mid,t,ts,lo,hi,valid,change,still,next⟩ := step p pid aid (fuel-400) fn adder z s st tail range old ok
    obtain ⟨f,finished,last,lower,upper,valid',run,retained,final⟩ := ih (r+1) (by omega) t ts mid (by omega) valid still next
    exact ⟨f,finished,last,by omega,by omega,valid',.step change run,retained,final⟩

end NativeProof.MatrixRows
