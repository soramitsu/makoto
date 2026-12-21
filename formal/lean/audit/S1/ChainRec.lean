import ChainLocal
import DynamicLocal
import DynamicRun

/-! A recursive entry borrows three full arrays after the last allocation
attempt. The caller's locals stay in the saved frame. All local slots of
the callee start empty, including every option and box position. -/
namespace Makoto.S1.Chain

variable {s t : Frame} {a : Roots} {sizes : Nat → Nat} {k : Nat} {x : Int}

def initial (a : Roots) (k : Nat) (x : Int) : Frame :=
  let seed := setSlot (setSlot (fun _ => none) 4 (some (.num .u8 x))) 3 (some (.num .usize k))
  setSlot (setSlot (setSlot seed 2 (some (.array (a 2)))) 1 (some (.array (a 1))))
    0 (some (.array (a 0)))

theorem initial_free (a : Roots) (k : Nat) (x : Int) {j : Nat} (later : 4 < j) :
    initial a k x j = none := by
  simp [initial,setSlot,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,
    show j ≠ 3 by omega,show j ≠ 4 by omega]

theorem initial_roots (a : Roots) (k : Nat) (x : Int) (j : Nat) (lt : j < 3) :
    initial a k x j = some (.array (a j)) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

private theorem read_root (ok : State sizes s a) (j : Nat) (lt : j < 3) :
    Loans.read s (Loans.projected j j []) = some (.array (a j)) := by
  simp [Loans.read,Loans.projected,readView,view,ok.root j lt,descend,Value.allowed,
    Loans.allowed_all_iff.mpr (ok.live j lt),guard]

theorem prepare_rec (ok : State sizes s a) (idx : s 6 = some (.num .usize k))
    (byte : s 4 = some (.num .u8 x)) :
    Mixed.prepare s recPlan = some (s,initial a k x) := by
  have check : recPlan.check s = true := rfl
  have count : operand s (.copy 6) = some (.num .usize k,s) := by
    simp [operand,readSlot,idx,Value.num,Value.allowed,guard]
  have arg : operand s (.copy 4) = some (.num .u8 x,s) := by
    simp [operand,readSlot,byte,Value.num,Value.allowed,guard]
  let seed := setSlot (setSlot (fun _ => none) 4 (some (.num .u8 x))) 3 (some (.num .usize k))
  have staged : Mixed.stage s recPlan.values (Mixed.install recPlan.supplied) = some (s,seed) := by
    simp [recPlan,Mixed.stage,count,arg,Mixed.install,seed]
  have saved : Loans.snapshot s seed recPlan.loans = some (initial a k x) := by
    unfold Loans.snapshot
    rw [if_pos ⟨by decide,rfl,rfl⟩]
    change (do
      let p ← Loans.read s (Loans.projected 0 0 [])
      let b ← (do
        let q ← Loans.read s (Loans.projected 1 1 [])
        let c ← (do
          let r ← Loans.read s (Loans.projected 2 2 [])
          return setSlot seed 2 (some r))
        return setSlot c 1 (some q))
      return setSlot b 0 (some p)) = _
    rw [read_root ok 0 (by decide),read_root ok 1 (by decide),read_root ok 2 (by decide)]
    rfl
  simp [Mixed.prepare,check,staged,saved,guard]

def restore (s : Frame) (a : Roots) :=
  setSlot (setSlot (setSlot s 0 (some (.array (a 0)))) 1 (some (.array (a 1))))
    2 (some (.array (a 2)))

theorem finish_rec (s : Frame) (ok : State sizes t a) :
    Mixed.finish recPlan s t .unit = some (restore s a) := by
  have available : Mixed.returned recPlan t = true := by
    simp [Mixed.returned,recPlan,readSlot,ok.root 0 (by decide),ok.root 1 (by decide),
      ok.root 2 (by decide),Value.allowed,Loans.allowed_all_iff.mpr (ok.live 0 (by decide)),
      Loans.allowed_all_iff.mpr (ok.live 1 (by decide)),Loans.allowed_all_iff.mpr (ok.live 2 (by decide)),guard]
  have back : Loans.restore t recPlan.loans s = some (restore s a) := by
    change (do
      let p ← t 0
      let u ← assign s ⟨0,[]⟩ p
      let q ← t 1
      let v ← assign u ⟨1,[]⟩ q
      let r ← t 2
      assign v ⟨2,[]⟩ r) = _
    rw [ok.root 0 (by decide),ok.root 1 (by decide),ok.root 2 (by decide)]
    rfl
  simp only [Mixed.finish,available,back]
  rfl

theorem State.restore (s : Frame) (ok : State sizes t a) : State sizes (Chain.restore s a) a := by
  refine ⟨?_,ok.size,ok.live,ok.copyable⟩
  intro j lt
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

theorem restore_preserves (s : Frame) (a : Roots) {j : Nat} (pos : 2 < j) :
    restore s a j = s j := by
  simp [restore,setSlot,show j ≠ 2 by omega,show j ≠ 1 by omega,show j ≠ 0 by omega]

end Makoto.S1.Chain
