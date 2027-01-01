import FrameFlatTrace
import FrameSlotControls
import FrameHeapControls

/-! Rows for the slot operations of the interpreter, which frame_slots.mkt
    prints from the functions of toolchain/interp. The values in them are
    those of the cases that the value model already had. What a slot is made
    of is that of FrameFlatStorage. -/

namespace NativeProof.Frames.Flat.Controls
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage (Kind Live)
open Storage.Memory (Heap Slot File)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- What the frame of a case holds and what the host holds besides it. -/
structure Case where
  slot : Slot
  words : List Nat := []
  extra : Slot := .uninit
  host : List Nat := []
  index : Nat := 0

def Case.heap (c : Case) : Heap := ⟨fun _ => .words c.words,fun _ => .flag false⟩

/-- Slot 1 has the index of the write. Slot 3 takes the copy. -/
def Case.file (c : Case) (copy : Slot) : File :=
  #[c.slot,.val (.number .size c.index),c.extra,copy,.uninit]

abbrev Seen := Heap × Slot

def first (h : Heap) (s : File) : Seen := (h,s[0]?.getD .unknown)

/-- The slot and the copy `x` after a word was written through the slot. -/
def Case.write (c : Case) (x : Slot) : List (Option Seen) :=
  match exec Vector.available c.host c.heap [] (c.file x) (.assign ⟨0,some 1⟩ (.number .word 7)) with
  | none => [none,some (c.heap,x)]
  | some (g,u) => [some (first g u),some (g,x)]

/-- One list for the case, one for the copy with the write, one for the
    shared loan with a write and one for the mutable loan with its return. -/
def Case.parts (c : Case) : List (List (Option Seen)) :=
  let h := c.heap
  let s := c.file .uninit
  let written := match fetch s (.copy 0) with
    | none => [none]
    | some x => some (first h (c.file x)) :: c.write x
  let shared := match lend s 0 [.shared 0] with
    | some (t,[x],_) => some (first h t) :: some (h,x) :: c.write x
    | _ => [none]
  let lent := match lend s 0 [.mutable 0] with
    | some (t,[x],roots) => [some (first h t),some (h,x),
        ((blocks Vector.available c.host).settle #[x] t roots 4 (.val (.flag true))).map (first h)]
    | _ => [none]
  [[some (first h s)],written,shared,lent]

def fields : Option Seen → List Nat
  | none | some (_,.uninit) => [0]
  | some (_,.ghost) => [4]
  | some (_,.unknown) => [5]
  | some (_,.val (.flag b)) => [1,b.toNat]
  | some (_,.val (.words xs)) => 1 :: xs.length :: xs
  | some (h,.shared a) => match h.shared a with
    | .words xs => 2 :: xs.length :: xs
    | _ => [6]
  | _ => [6]

def Case.row (c : Case) : List Nat :=
  match c.parts with
  | start :: rest => start.flatMap fields ++ c.index :: rest.flatten.flatMap fields
  | [] => []

/-- An array of its own, one that another slot holds as well and one that
    the host holds as well. -/
def array : Kind → List Nat → Nat → Case
  | .val,[],i => {slot := .val (.words []), index := i}
  | .val,xs,i => {slot := .shared 1, words := xs, index := i}
  | .shared,xs,i => {slot := .shared 1, words := xs, extra := .shared 1, index := i}
  | .borrowed,xs,i => {slot := .shared 1, words := xs, host := [1], index := i}

/-- The 94 cases of the value model with the storage of each. -/
def pairs : List (Storage.Cell × Case) :=
  [(.uninit,{slot := .uninit}),(.ghost,{slot := .ghost}),(.unknown,{slot := .unknown}),
    (.live ⟨.val,.flag true⟩,{slot := .val (.flag true)})] ++
  [Kind.val,.shared,.borrowed].flatMap fun k =>
    [0,1,18446744073709551615].flatMap fun x =>
      (List.range 4).flatMap fun size =>
        (List.range (size+1)).map fun i =>
          (Storage.Controls.words k (List.replicate size x),array k (List.replicate size x) i)

def rows : List (List Nat) := pairs.map fun q => q.2.row

/-! The value model on the same cases. -/

def cellValue : Option Storage.Cell → Option Value
  | some c => c.value
  | none => none

def model (c : Storage.Cell) (i : Nat) : List (List (Option Value)) :=
  let s := #[c,Storage.Controls.index i]
  let write := fun t : Storage.Locals =>
    (Storage.assign t ⟨0,some 1⟩ (.number .word 7)).bind fun u => cellValue u[0]?
  let written := match Storage.operand s (.copy 0) with
    | none => [none]
    | some (x,t) => [cellValue t[0]?,write t,some x.value]
  let shared := match Storage.loan s 0 with
    | none => [none]
    | some (x,t) => [cellValue t[0]?,some x.value,write t,some x.value]
  let lent := match Storage.take s 0 with
    | none => [none]
    | some (x,t) => [cellValue t[0]?,some x.value,
        (Storage.store t 0 x).bind fun u => cellValue u[0]?]
  [[cellValue s[0]?],written,shared,lent]

def seenValue : Option Seen → Option Value
  | some (h,x) => x.contents h
  | none => none

/-- Every value in the new rows is the value of the model at that place. -/
theorem sameValues : pairs.all (fun q =>
    q.2.parts.map (List.map seenValue) == model q.1 q.2.index) = true := by rfl'

/-- The rows of the value model that the cases stand for are the old ones. -/
theorem sameCases : pairs.map (fun q => Storage.Controls.sample q.1 q.2.index) =
    Storage.Controls.samples := by rfl'

theorem count : rows.length = 94 := by rfl'

/-- A lent array leaves its slot and comes back to it. A copy and a shared
    loan add a holder. A write with a second holder takes a new block. -/
theorem copyOnWrite : (array .shared [2] 0).row =
    [2,1,2,0,2,1,2,2,1,7,2,1,2,2,1,2,2,1,2,2,1,7,2,1,2,0,2,1,2,2,1,2] := by rfl'

run_cmd do
  checkNativeProofAxioms ``sameValues
  checkNativeProofAxioms ``sameCases
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``copyOnWrite

end NativeProof.Frames.Flat.Controls
