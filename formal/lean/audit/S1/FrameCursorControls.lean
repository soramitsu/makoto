import FrameExecution
import FrameControls

/-! Positive and negative tests reduce the executable driver in the
    kernel. The helper uses the same typed program as the independent
    hand-constructed histories in FrameControls. -/
namespace NativeProof.Frames.Cursor.Controls
open RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure Frames.Controls
set_option autoImplicit false
set_option maxHeartbeats 1500000

def initial : Machine := start root args

def returnedParams : Slots := #[some (.words [1]),some (.words [2]),some (.number .size 1)]

theorem exact (answer : Bool) :
    execute (program answer) 15 initial = some (9,.flag answer,returnedParams) := by
  cases answer <;> rfl

theorem uniform (answer : Bool) :
    execute (program answer) budget initial = some (9,.flag answer,returnedParams) :=
  fixed (f := root) (args := args) (fuel := 15) (exact answer)

theorem short (answer : Bool) : execute (program answer) 14 initial = none := by
  cases answer <;> rfl

theorem limits :
    next (program true) (.active maxSteps [fresh root args none]) = none ∧
    next (program true) (.active 0 [⟨#[],[.block [] 1],⟨0,none⟩⟩]) = none ∧
    next (program true) (.active 0 [⟨#[],[],⟨0,none⟩⟩]) = none := by
  exact ⟨rfl,rfl,rfl⟩

def mixed : List TArg := [.shared 2,.mutable 1,.value (.bool true),.mutable 0]

def caller : Slots := #[some (.flag true),some (.flag false),some (.words [5])]
def held : Slots := #[none,none,some (.words [5])]
def finals : Slots :=
  #[some (.words [5]),some (.flag true),some (.flag true),some (.flag false),some (.flag true)]

theorem sparse :
    bind caller 0 mixed =
      some ⟨[.words [5],.flag false,.flag true,.flag true],held,[(1,1),(3,0)]⟩ ∧
    bind caller 0 [.mutable 0,.shared 0] = none ∧
    writeRoots (truncate finals 4) held (entries 0 mixed) =
      some #[some (.flag false),some (.flag true),some (.words [5])] ∧
    writeRoots (truncate finals 3) held (entries 0 mixed) = none ∧
    writeRoots (truncate finals 4) held [(1,1),(1,0)] = none ∧
    writeRoots (truncate finals 4) held [(4,0)] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The result is stored last even if its destination was written back. -/
theorem overwrite :
    finish 11 finals ⟨4,some ⟨0,entries 0 mixed⟩⟩ [⟨held,[],⟨3,none⟩⟩] (.flag true) =
      some (.active 11 [⟨#[some (.flag true),some (.flag true),some (.words [5])],
        [],⟨3,none⟩⟩]) := rfl

run_cmd do
  checkNativeProofAxioms ``exact
  checkNativeProofAxioms ``uniform
  checkNativeProofAxioms ``short
  checkNativeProofAxioms ``limits
  checkNativeProofAxioms ``sparse
  checkNativeProofAxioms ``overwrite

end NativeProof.Frames.Cursor.Controls
