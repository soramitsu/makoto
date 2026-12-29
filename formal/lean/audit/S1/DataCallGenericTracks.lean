import DataCallGenericBounds

/-! Track the control and data of the generic exchange up to its unique call. Check the
    context at that site and prove no step can revisit it, for any choice
    of step limit, stack depth or driver fuel. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

inductive At (xs : List UInt8) (i j : Nat) (b : Budget) : Config Window → State → Prop where
  | begin : At xs i j b (cfg 0) (run b (startStore xs i j))
  | first : At xs i j b (cfg 1) (run b (firstStore xs i j))
  | second : At xs i j b (cfg 2) (run b (callStore xs i j))
  | returned (s : State) : At xs i j b (cfg 3) s

variable {xs : List UInt8} {i j : Nat} {b : Budget} {c : Config Window} {s : State} {d : Change}

theorem locate [Meaning] (h : Input xs i j) (atPc : At xs i j b c s) : Located [call i j] program c s := by
  intro w k x next dst target actual ghosts f g top found kind fn _
  cases atPc <;> cases top <;> cases found <;> cases kind
  cases fn
  exact ⟨call i j,by simp,rfl,rfl,rfl,rfl,describes h⟩

theorem preserve (h : Input xs i j) (atPc : At xs i j b c s) (go : Go machine engine program caller b c s d) :
    At xs i j b (step machine program b d.advice c).state d.data := by
  rcases go with ⟨ok,_,running,_⟩
  cases atPc with
  | begin =>
    rw [first h] at ok
    cases ok
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,atom,act]
    split <;> exact .first
  | first =>
    rw [second h] at ok
    cases ok
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,atom,act]
    split <;> exact .second
  | second =>
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,invoke,program,Exchange.swap]
    repeat' split
    all_goals exact .returned _
  | returned =>
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan] at running
    repeat' split at running
    all_goals contradiction

def tracks [Meaning] (h : Input xs i j) (m : Store) (begins : Begins program 1 (values xs i j) b caller c m) :
    Tracks [call i j] program caller b c (boot caller 1 m b) := by
  obtain ⟨_,_,pc,_,start⟩ := begins
  have init : beginAt machine program 1 = some (cfg 0) := rfl
  rw [init] at pc
  rw [prepared h] at start
  cases pc
  cases start
  exact ⟨At xs i j b,.begin,locate h,preserve h⟩

#print axioms locate
#print axioms preserve
#print axioms tracks
end Makoto.S1.Raw.Full.Calls.Separation.Generic
