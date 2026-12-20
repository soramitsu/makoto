import MultiSyntax
import MixedAdapter
import DynamicRun
import DynamicLocal

/-! Each recursive frame borrows both complete array roots. The index
comes from the decrement in slot 5. Preparation copies it and the byte
into slots 2 and 3 before the callee's first guard. -/
namespace Makoto.S1.Multi

variable {s t : Frame} {xs ys : List Value} {i : Nat} {x : Int}

def initial (xs ys : List Value) (i : Nat) (x : Int) : Frame :=
  setSlot (setSlot (setSlot (setSlot (fun _ => none) 3 (some (.num .u8 x)))
    2 (some (.num .usize i))) 1 (some (.array ys))) 0 (some (.array xs))

theorem initial_free (xs ys : List Value) (i : Nat) (x : Int) {j : Nat} (upper : 3 < j) :
    initial xs ys i x j = none := by
  simp [initial,setSlot,show j ≠ 0 by omega,show j ≠ 1 by omega,
    show j ≠ 2 by omega,show j ≠ 3 by omega]

theorem prepare_rec (p : s 0 = some (.array xs)) (q : s 1 = some (.array ys))
    (left : ∀ v ∈ xs, v.allowed .read = true) (right : ∀ v ∈ ys, v.allowed .read = true)
    (idx : s 5 = some (.num .usize i)) (arg : s 3 = some (.num .u8 x)) :
    Mixed.prepare s recPlan = some (s,initial xs ys i x) := by
  have check : recPlan.check s = true := rfl
  have count : operand s (.copy 5) = some (.num .usize i,s) := by
    simp [operand,readSlot,idx,Value.num,Value.allowed,guard]
  have byte : operand s (.copy 3) = some (.num .u8 x,s) := by
    simp [operand,readSlot,arg,Value.num,Value.allowed,guard]
  let seed := setSlot (setSlot (fun _ => none) 3 (some (.num .u8 x))) 2 (some (.num .usize i))
  have staged : Mixed.stage s recPlan.values (Mixed.install recPlan.supplied) = some (s,seed) := by
    simp [recPlan,Mixed.stage,count,byte,Mixed.install,seed]
  have readP : Loans.read s (Loans.projected 0 0 []) = some (.array xs) := by
    simp [Loans.read,Loans.projected,readView,view,p,descend,
      Value.allowed,Loans.allowed_all_iff.mpr left,guard]
  have readQ : Loans.read s (Loans.projected 1 1 []) = some (.array ys) := by
    simp [Loans.read,Loans.projected,readView,view,q,descend,
      Value.allowed,Loans.allowed_all_iff.mpr right,guard]
  have saved : Loans.snapshot s seed recPlan.loans = some (initial xs ys i x) :=
    Loans.snapshot_two (by decide) rfl rfl readP readQ
  simp [Mixed.prepare,check,staged,saved,guard]

def restore (s : Frame) (xs ys : List Value) :=
  setSlot (setSlot s 0 (some (.array xs))) 1 (some (.array ys))

theorem finish_rec (s : Frame) (p : t 0 = some (.array xs)) (q : t 1 = some (.array ys))
    (left : ∀ v ∈ xs, v.allowed .read = true) (right : ∀ v ∈ ys, v.allowed .read = true) :
    Mixed.finish recPlan s t .unit = some (restore s xs ys) := by
  have available : Mixed.returned recPlan t = true := by
    simp [Mixed.returned,recPlan,readSlot,p,q,Value.allowed,
      Loans.allowed_all_iff.mpr left,Loans.allowed_all_iff.mpr right,guard]
  have back : Loans.restore t recPlan.loans s = some (restore s xs ys) := by
    change (do
      let a ← t 0
      let u ← assign s ⟨0,[]⟩ a
      let b ← t 1
      assign u ⟨1,[]⟩ b) = _
    rw [p,q]
    rfl
  simp only [Mixed.finish,available,back]
  rfl

end Makoto.S1.Multi
