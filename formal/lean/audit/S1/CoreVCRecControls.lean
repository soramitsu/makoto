import CoreVCRecExample
import CoreVCRecOutcomes
import CoreVCRecStuck
import CoreVCRecSwap

/-! Distinguish an actual nonreturning program from a successful execution
whose declared measure is wrong. Both must keep their false goal open. -/
namespace Makoto.S1.CoreVC.Calls.Rec
open Bridge
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

namespace Climb

theorem unique_result (x y : Int) (rx : 0 ≤ x ∧ x ≤ 255) (ry : 0 ≤ y ∧ y ≤ 255) :
    ∃ t, Answer climb code [x,y] t (x*2+y) ∧
      ∀ out, Runs prog 5 [x,y] out ↔ out = (t,x*2+y) := by
  obtain ⟨_,t,d,ok,_,done⟩ := all_inputs x y rx ry
  have run : Runs prog 5 [x,y] (t,x*2+y) :=
    ⟨32,d,.inl (done 32 d (Nat.le_refl _) (Nat.le_refl _)).1⟩
  exact ⟨t,ok,fun _ => ⟨fun h => deterministic h run,fun eq => eq.symm ▸ run⟩⟩

theorem missing :
    procedure prog ranks 5 {climb with decreases := []} 32 = none ∧
    procedure prog ranks 5 climb 1 = none := by
  exact ⟨by core_refl,by core_refl⟩

end Climb

namespace Stuck

def climb := (prog.fns[5]?).get (by core_refl)
def code := (body climb).get (by core_refl)

private def blockSelf (r : Runner) : Runner := fun i args =>
  if i = 5 ∧ args = [0,1] then none else r i args

private theorem same {r : Runner} (bad : r 5 [0,1] = none) : blockSelf r = r := by
  funext i args
  unfold blockSelf
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact bad.symm
  · rfl

/-- Even with an arbitrary continuation, the first call reached on input
(0,1) must request a result for the very same procedure and arguments. -/
private theorem prefix_fails :
    (fun (r : Runner) (m : Nat) => execute (blockSelf r) climb (m+5) code.stmts
      (initial [0,1])) = (fun _ _ => none) := by core_refl

theorem step_fails {r : Runner} (bad : r 5 [0,1] = none) (m : Nat) :
    execute r climb m code.stmts (initial [0,1]) = none := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n+5 =>
    rw [← same bad]
    exact congrFun (congrFun prefix_fails r) n

theorem no_result (m d : Nat) :
    dispatch prog m d 5 [0,1] = none ∧ direct prog m d 5 [0,1] = none := by
  have pos : prog.fns[5]? = some climb := by core_refl
  have read : body climb = some code := by core_refl
  have arity : climb.params.length = 2 := by core_refl
  have pre : code.pre = [] := by core_refl
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    constructor
    · rw [dispatch]
      have check : checkPre (initial [0,1]) code.pre = true := by rw [pre]; rfl
      simp [pos,read,arity,check,guard,step_fails ih.1 m]
    · rw [direct]
      simp [pos,read,step_fails ih.2 m]

theorem empty (out : State × Int) : ¬ Runs prog 5 [0,1] out := by
  rintro ⟨m,d,h⟩
  rw [(no_result m d).1,(no_result m d).2] at h
  simp at h

theorem unsound : ¬ Checked prog 32 := by
  intro checked
  have adm : Admitted climb code [0,1] := by
    refine ⟨by change 2 = climb.params.length; core_refl,
      two_bytes (by core_refl) (by core_refl) (by decide) (by decide),?_⟩
    rw [show code.pre = [] by core_refl]
    simp [TrueAt]
  obtain ⟨_,_,depth,_,done⟩ :=
    at_five checked (by core_refl) (by core_refl) (by core_refl) _ adm
  have ok := (done 32 depth (Nat.le_refl _) (Nat.le_refl _)).2
  rw [(no_result 32 depth).2] at ok
  contradiction

#print axioms no_result
end Stuck

namespace Swap

def climb := (prog.fns[5]?).get (by core_refl)

theorem resets :
    components climb = [.localVar 1,.localVar 0] ∧
    ¬ Smaller climb (initial [0,1]) (initial [1,0]) ∧
    (direct prog 32 3 5 [1,0]).map Prod.snd = some 2 := by
  have rank : components climb = [.localVar 1,.localVar 0] := by core_refl
  refine ⟨rank,?_,by core_refl⟩
  simp [Smaller,rank,Tuple.Less,value,eval,initial]

end Swap
end Makoto.S1.CoreVC.Calls.Rec
