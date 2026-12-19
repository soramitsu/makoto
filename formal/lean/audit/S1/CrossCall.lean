import CrossSafe
import MixedAdapter
import DynamicRun
import DynamicLocal

/-! Recursive calls pass the entire updated array as an exclusive root
and copy the new counter and the byte. The callee starts with no live
temporaries. Return checks the entire array before restoring it. -/
namespace Makoto.S1.Cross

variable {s t : Frame} {xs : List Value} {i : Nat} {x : Int}

def initial (xs : List Value) (i : Nat) (x : Int) : Frame :=
  setSlot (setSlot (setSlot (fun _ => none) 2 (some (.num .u8 x)))
    1 (some (.num .usize i))) 0 (some (.array xs))

theorem initial_free (xs : List Value) (i : Nat) (x : Int) {j : Nat} (upper : 2 < j) :
    initial xs i x j = none := by
  simp [initial,setSlot,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega]

theorem prepare_rec (base : s 0 = some (.array xs)) (live : ∀ v ∈ xs, v.allowed .read = true)
    (idx : s 4 = some (.num .usize i)) (arg : s 2 = some (.num .u8 x)) :
    Mixed.prepare s recPlan = some (s,initial xs i x) := by
  have check : recPlan.check s = true := rfl
  have count : operand s (.copy 4) = some (.num .usize i,s) := by
    simp [operand,readSlot,idx,Value.num,Value.allowed,guard]
  have byte : operand s (.copy 2) = some (.num .u8 x,s) := by
    simp [operand,readSlot,arg,Value.num,Value.allowed,guard]
  let seed := setSlot (setSlot (fun _ => none) 2 (some (.num .u8 x))) 1 (some (.num .usize i))
  have staged : Mixed.stage s recPlan.values (Mixed.install recPlan.supplied) = some (s,seed) := by
    simp [recPlan,Mixed.stage,count,byte,Mixed.install,seed]
  have read : Loans.read s Dynamic.rootLoan = some (.array xs) := by
    simp [Loans.read,Dynamic.rootLoan,Loans.projected,readView,view,base,descend,
      Value.allowed,Loans.allowed_all_iff.mpr live,guard]
  have saved : Loans.snapshot s seed recPlan.loans = some (initial xs i x) :=
    Loans.snapshot_one rfl read
  simp [Mixed.prepare,check,staged,saved,guard]

theorem finish_rec (s : Frame) (base : t 0 = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true) :
    Mixed.finish recPlan s t .unit = some (setSlot s 0 (some (.array xs))) := by
  have available : Mixed.returned recPlan t = true := by
    simp [Mixed.returned,recPlan,readSlot,base,Value.allowed,Loans.allowed_all_iff.mpr live,guard]
  have back : Loans.restore t recPlan.loans s = some (setSlot s 0 (some (.array xs))) := by
    change (t 0).bind (fun v => (assign s ⟨0,[]⟩ v).bind some) = _
    rw [base]
    rfl
  simp only [Mixed.finish,available,back]
  rfl

end Makoto.S1.Cross
