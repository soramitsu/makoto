import FrameSlotHistory
import FrameCursorControls

/-! Storage-sensitive examples and inputs for a differential check of
    the reviewed Rust Slot methods. The standalone comparison observes
    tags as well as values, including the source of each snapshot. -/
namespace NativeProof.Frames.Storage.Controls
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure Frames.Controls
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def run (p : Program) : Nat → Machine → Option Machine
  | 0, x => some x
  | fuel+1, x => do run p fuel (← next p x)

def finalParams : Locals :=
  #[.live ⟨.val,.words [1]⟩,.live ⟨.val,.words [2]⟩,.live ⟨.val,.number .size 1⟩]

theorem returns (answer : Bool) :
    run (program answer) 15 (start root args) =
      some (.returned 9 (.flag answer) finalParams) := by
  cases answer <;> rfl'

def words (kind : Kind) (ns : List Nat) : Cell := .live ⟨kind,.words ns⟩
def index (i : Nat) : Cell := .live ⟨.val,.number .size i⟩

theorem detach :
    assign #[words .borrowed [2],index 0] ⟨0,some 1⟩ (.number .word 7) =
      some #[words .val [7],index 0] ∧
    assign #[words .shared [2],index 0,words .shared [2]] ⟨0,some 1⟩ (.number .word 7) =
      some #[words .shared [7],index 0,words .shared [2]] ∧
    assign #[words .val [2],index 1] ⟨0,some 1⟩ (.number .word 7) = none := by
  exact ⟨by rfl',by rfl',by rfl'⟩

theorem transfer :
    bind #[words .val [2],words .borrowed [3]] 0 [.shared 0,.mutable 1] =
      some ⟨[⟨.shared,.words [2]⟩,⟨.borrowed,.words [3]⟩],
        #[words .shared [2],.uninit],[(1,1)]⟩ ∧
    writeRoots #[.uninit,words .shared [4]] #[words .shared [2],.uninit] [(1,1)] =
      some #[words .shared [2],words .shared [4]] ∧
    bind #[words .val [1]] 0 [.mutable 0,.value (.copy 0)] = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem inactive :
    loan #[.uninit] 0 = none ∧ take #[.unknown] 0 = none ∧
    operand #[.ghost] (.copy 0) = none ∧ take #[] 0 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def tag : Kind → Nat
  | .val => 1
  | .shared => 2
  | .borrowed => 3

def fields : Cell → List Nat
  | .uninit => [0]
  | .ghost => [4]
  | .unknown => [5]
  | .live ⟨k,.words xs⟩ => tag k :: xs.length :: xs
  | .live ⟨k,.flag b⟩ => [tag k,if b then 1 else 0]
  | .live ⟨k,.number _ n⟩ => [tag k,n]

def first (s : Locals) : List Nat := fields (s[0]?.getD .uninit)

/-- With each original slot compare operand copying, lending its
    value, taking it and writing a word through its original root. -/
def sample (c : Cell) (i : Nat) : List Nat :=
  let s := #[c,index i]
  let op := match operand s (.copy 0) with
    | none => [0]
    | some (x,t) =>
      let updated := match assign t ⟨0,some 1⟩ (.number .word 7) with
        | none => [0]
        | some u => first u
      first t ++ updated ++ fields (.live x)
  let share := match loan s 0 with
    | none => [0]
    | some (x,t) => first t ++ fields (.live x)
  let moved := match take s 0 with
    | none => [0]
    | some (x,t) => first t ++ fields (.live x)
  fields c ++ [i] ++ op ++ share ++ moved

def samples : List (List Nat) :=
  [Cell.uninit,.ghost,.unknown,.live ⟨.val,.flag true⟩].map (fun c => sample c 0) ++
  [Kind.val,.shared,.borrowed].flatMap fun k =>
    [0,1,18446744073709551615].flatMap fun x =>
      (List.range 4).flatMap fun size =>
        (List.range (size+1)).map fun i => sample (words k (List.replicate size x)) i

theorem count : samples.length = 94 := by decide

run_cmd do
  checkNativeProofAxioms ``returns
  checkNativeProofAxioms ``detach
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``inactive
  checkNativeProofAxioms ``count

end NativeProof.Frames.Storage.Controls
