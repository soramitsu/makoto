import DataCallContextExchange

/-! Track the control and data of Exchange up to its unique call. Check the
    context at that site and prove no step can revisit it, for any choice
    of step limit, stack depth or driver fuel. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Exchange
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

inductive At (b : Budget) : Config Window → State → Prop where
  | begin : At b (cfg 0) (run b startStore)
  | first : At b (cfg 1) (run b firstStore)
  | second : At b (cfg 2) (run b callStore)
  | returned (s : State) : At b (cfg 3) s

variable {b : Budget} {c : Config Window} {s : State} {d : Change}

theorem locate [Meaning] (atPc : At b c s) : Located [call] program c s := by
  intro w k x next dst i xs ghosts f g top found kind fn _
  cases atPc <;> cases top <;> cases found <;> cases kind
  cases fn
  exact ⟨call,by simp,rfl,rfl,rfl,rfl,describes⟩

theorem preserve (atPc : At b c s) (go : Go machine engine program caller b c s d) :
    At b (step machine program b d.advice c).state d.data := by
  rcases go with ⟨ok,_,running,_⟩
  cases atPc with
  | begin =>
    rw [first] at ok
    cases ok
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,atom,act]
    split <;> exact .first
  | first =>
    rw [second] at ok
    cases ok
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,atom,act]
    split <;> exact .second
  | second =>
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan,invoke,program,swap]
    repeat' split
    all_goals exact .returned _
  | returned =>
    simp [cfg,step,dispatch,machine,Raw.advance,code,fetch,locking,plan] at running
    repeat' split at running
    all_goals contradiction

def tracks [Meaning] (m : Store) (begins : Begins program 1 values b caller c m) :
    Tracks [call] program caller b c (boot caller 1 m b) := by
  obtain ⟨_,_,pc,_,start⟩ := begins
  have h : beginAt machine program 1 = some (cfg 0) := rfl
  rw [h] at pc
  rw [prepared] at start
  cases pc
  cases start
  exact ⟨At b,.begin,locate,preserve⟩

#print axioms locate
#print axioms preserve
#print axioms tracks

end Makoto.S1.Raw.Full.Calls.Separation.Exchange
