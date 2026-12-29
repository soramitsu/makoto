import FrameRefinement

/-! A concrete frame history with a mutable argument. The helper
    clears the loop flag and returns the selected verdict. Re-entering
    the pre-head and inspecting the updated flag costs the seventh tick.
    The final branch then returns the helper's answer. -/
namespace NativeProof.Frames.Controls
open CoreExec RuntimeTrace RuntimeFrame RuntimeMachine TypeErasure RuntimeEntry
set_option autoImplicit false
set_option maxHeartbeats 1500000

def root : TypedFn :=
  ⟨[.slice, .slice, .size, .flag, .flag],
    ⟨[(.shared,.slice), (.shared,.slice), (.value,.size)], .flag⟩,
    [.letv 3 (.use (.bool true)), .loop [] (.copy 3) [.call 4 1 [.mutable 3]],
      .branch (.copy 3) [.ret (.bool false)] [.ret (.copy 4)]]⟩

def child (result : Bool) : TypedFn :=
  ⟨[.flag], ⟨[(.mutable,.flag)], .flag⟩,
    [.assign ⟨0,none⟩ (.bool false), .ret (.bool result)]⟩

def program (answer : Bool) : Program
  | 0 => some root
  | 1 => some (child answer)
  | _ => none

def args : List Value := params [1] [2] 1

def frame (on : Bool) (out : Option Value) : Slots :=
  #[some (.words [1]), some (.words [2]), some (.number .size 1), some (.flag on), out]

theorem sample (answer : Bool) :
    Entry (program answer) maxSteps maxDepth 0 args (.flag answer) 9 := by
  refine ⟨root,rfl,by decide,by decide,by decide,?_⟩
  refine .next (.update (m := 1) (t := frame true none) rfl (.letv rfl rfl)) ?_
  refine .next (.loop (m := 2) rfl) ?_
  refine .next (.top (m := 3) rfl) ?_
  refine .next .pop ?_
  refine .next (.again rfl) ?_
  refine .next (.call (m := 4) (f := child answer) (params := [.flag true])
    rfl rfl rfl (Nat.le_refl 1) rfl) ?_
  refine .next (.update (m := 5) (t := #[some (.flag false)]) rfl (.assign rfl rfl)) ?_
  refine .next (.ret (m := 6) (v := .flag answer) rfl rfl) ?_
  refine .next (.resume (post := frame false none)
    (next := frame false (some (.flag answer))) rfl rfl) ?_
  refine .next .pop ?_
  refine .next .body ?_
  refine .next (.top (m := 7) rfl) ?_
  refine .next .pop ?_
  refine .next (.stop rfl) ?_
  refine .next (.branch (m := 8) (b := false) rfl rfl) ?_
  refine .next (.ret (m := 9) (v := .flag answer) rfl rfl) ?_
  exact .finish

theorem exactResult (answer : Bool) (v : Bool) (used : Nat)
    (claimed : Entry (program answer) maxSteps maxDepth 0 args (.flag v) used) :
    v = answer ∧ used = 9 := by
  obtain ⟨report,ran,val,count⟩ := simulate (sample answer) _ (Nat.le_refl _)
  obtain ⟨other,also,hv,hu⟩ := simulate claimed _ (Nat.le_refl _)
  rw [ran] at also
  cases also
  exact ⟨hv.symm.trans val,hu.symm.trans count⟩

theorem rejected :
    (¬Entry (program true) maxSteps maxDepth 0 args (.flag true) 8) ∧
    (¬Entry (program true) maxSteps maxDepth 0 args (.flag true) 10) ∧
    (¬Entry (program false) maxSteps maxDepth 0 args (.flag true) 9) ∧
    (¬Entry (program true) maxSteps maxDepth 0 args (.flag false) 9) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · cases (exactResult _ _ _ h).2
  · cases (exactResult _ _ _ h).2
  · cases (exactResult _ _ _ h).1
  · cases (exactResult _ _ _ h).1

theorem noTick {z : State} :
    ¬Step (program true) 8 2 (.live 8 [] (frame false (some (.flag true)))
      [.block [.ret (.copy 4)]]) z := by
  intro go
  cases go with
  | update _ ran => cases ran
  | ret cost _ => cases cost

theorem noDepth {z : State} :
    ¬Step (program true) 9 1 (.live 3 [] (frame true none)
      [.block [.call 4 1 [.mutable 3]]]) z := by
  intro go
  cases go with
  | update _ ran => cases ran
  | call _ _ _ _ room => cases room

theorem moved :
    bindArgs (frame true none) [.mutable 3] = some [.flag true] ∧
    RuntimeFrame.read (suspended (frame true none) [.mutable 3]) 3 = none ∧
    bindArgs (frame true none) [.mutable 3,.shared 3] = none ∧
    bindArgs (frame true none) [.mutable 3,.mutable 3] = none ∧
    restore #[none] 0 (suspended (frame true none) [.mutable 3]) [.mutable 3] = none ∧
    restore #[some (.flag false)] 0 (suspended (frame true none) [.mutable 3]) [.mutable 3] =
      some (frame false none) := by decide

run_cmd do
  checkNativeProofAxioms ``moved
  checkNativeProofAxioms ``sample
  checkNativeProofAxioms ``exactResult
  checkNativeProofAxioms ``rejected
  checkNativeProofAxioms ``noTick
  checkNativeProofAxioms ``noDepth

end NativeProof.Frames.Controls
