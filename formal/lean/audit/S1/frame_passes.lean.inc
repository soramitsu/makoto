import FrameRawPinned
import FrameFlatReplay

/-! Compare the rows that the interpreter printed before each pass with the
    model of its storage, and with every pass of the cursor driver.
      REQUESTS ROWS CODE SUMMARY
    The rows of the model go to standard output and its results to the error
    stream. CODE has the code that the interpreter made of the four kernel
    functions. SUMMARY gets the numbers of rows and of driver passes. -/
open Lean NativeProof NativeProof.Frames NativeProof.TypeErasure
open NativeProof.Frames.Raw.Pinned
set_option autoImplicit false

abbrev Old := Frames.Storage.Memory.World

/-- The words of a function as frame_slots.mkt prints them. -/
def words (f : TypedFn) : List Nat :=
  (Flat.code f).flatMap fun
    | .run (.letv d _) => [0,0,d]
    | .run (.bounds d _ _) => [0,1,d]
    | .run (.assign p _) => [0,2,p.var]
    | .run (.call d f _) => [0,3,d,f]
    | .run (.branch _ _ _) => [0,4]
    | .run (.loop _ _ _) => [0,6]
    | .run (.ret _) => [0,7]
    | .target t => [1,t]
    | .top => [2]
    | .slot => [3]
    | .test _ => [4]
    | .jump t => [5,t]
    | .fin => [6]

def cellValue : Frames.Vector.Readback.Cell → Option Value
  | .empty => none
  | .owned v => some v
  | .shared _ _ v => some v

/-- The row of the interpreter agrees with the driver on the statement count,
    the frames, what each owes to its caller and all values. -/
def beside (x : Old) (v : Flat.View) : Bool :=
  match x with
  | ⟨h,.active n frames⟩ =>
    n == v.ticks && frames.length == v.frames.length &&
      (frames.zip v.frames).all fun (f,g) =>
        Frames.Vector.Trace.link f.link == Frames.Vector.Trace.link g.link &&
          f.slots.toList.map (Frames.Storage.Memory.Slot.contents h) == g.slots.map cellValue
  | _ => false

/-- The cursors, the running one first, fit a position in the code. This is
    `Flat.Sits` as a test. -/
def sits (c : List Flat.Word) : List Frames.Cursor.Cursor → Nat → Bool
  | [],pc => match c[pc]? with
    | some .fin => true
    | _ => false
  | .block stmts n :: k,pc =>
    let last := pc + Flat.widths (stmts.drop n)
    sits c k last || match c[last]? with
      | some (.jump t) => sits c k t
      | _ => false
  | .loop h _ b .top :: k,pc => match c[pc]? with
    | some .top => sits c k (pc+5+Flat.widths h+Flat.widths b)
    | _ => false
  | .loop _ _ b .head :: k,pc => match c[pc]? with
    | some (.test _) => sits c k (pc+3+Flat.widths b)
    | _ => false
  | .loop _ _ _ .body :: k,pc => match c[pc]? with
    | some (.jump _) => sits c k (pc+1)
    | _ => false

/-- The driver and the model stand at the same places of all functions. -/
def related (x : Old) (w : Flat.Stored) : Bool :=
  match x,w with
  | ⟨_,.active _ frames⟩,⟨_,.active _ points⟩ =>
    (frames.reverse.zip points).all fun (f,u) =>
      match actualTyped u.fn with
      | some g => sits (Flat.code g) f.conts.reverse u.pc
      | none => false
  | _,_ => false

/-- The number of driver passes beside the rows. A driver pass that only
    removes a finished block can leave the interpreter where it is. -/
def follow (n : Nat) (x : Old) (states : List (Flat.Stored × Flat.View)) : Nat → Except String Nat
  | 0 => throw "too many passes"
  | fuel+1 => do
    match x,states with
    | ⟨_,.returned _ _ _⟩,[] => return n
    | _,[] => throw "the driver goes on after the interpreter returned"
    | ⟨_,.returned _ _ _⟩,_ => throw "the driver returned before the interpreter"
    | x,(w,v)::rest =>
      unless beside x v && related x w do throw s!"driver pass {n} has other values"
      let some y := Frames.Vector.next Frames.Vector.available actualTyped x | throw "the driver stopped"
      follow (n+1) y (if beside y v && related y w then states else rest) fuel

def states (w : Flat.Stored) (seen : List Flat.Stored) : Nat → List Flat.Stored
  | 0 => []
  | fuel+1 => match w with
    | ⟨_,.returned _ _ _⟩ => seen.reverse
    | w => match Flat.step (Flat.blocks Frames.Vector.available [1,2]) actualTyped w with
      | some y => states y (w::seen) fuel
      | none => []

def numbers (line : String) : IO (List Nat) := do IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse line)))

def main (args : List String) : IO Unit := do
  let [file,observed,code,summary] := args
    | throw (IO.userError "expected requests, observed rows, code and a summary file")
  let own := [5,6,7,8].filterMap actualTyped |>.map words
  unless (← (← IO.FS.lines code).toList.mapM numbers) == own do
    throw (IO.userError "the interpreter has other code for the kernel")
  let input ← IO.FS.Handle.mk observed .read
  let mut total := 0
  let mut passes := 0
  for line in ← IO.FS.lines file do
    let json ← IO.ofExcept (Json.parse line)
    unless (← IO.ofExcept (json.getObjValAs? String "op")) == "contradiction" do
      throw (IO.userError "unexpected kernel entry")
    let c : List Nat ← IO.ofExcept (json.getObjValAs? _ "cells")
    let w : List Nat ← IO.ofExcept (json.getObjValAs? _ "weights")
    let n : Nat ← IO.ofExcept (json.getObjValAs? _ "columns")
    let x := Flat.begin 8 typed8 (Flat.supply c w) 1 2 n
    let some (rows,ticks,answer) :=
        Flat.collect Frames.Vector.available [1,2] actualTyped Frames.Cursor.budget x []
      | throw (IO.userError "the model did not return a Boolean")
    let mut recorded := []
    let mut views := []
    for row in rows do
      let supplied ← numbers (← input.getLine)
      recorded := supplied :: recorded
      let some view := Flat.decode supplied | throw (IO.userError "unreadable pre-pass row")
      views := view :: views
      for edit in [supplied ++ [0],supplied.dropLast] do
        if (Flat.decode edit).isSome then
          throw (IO.userError "accepted an extended or truncated pre-pass row")
      IO.println row
    let some (steps,result) := Flat.invoke [1,2] actualTyped 8 typed8 c w n recorded.reverse
      | throw (IO.userError "pre-pass replay failed")
    unless steps == ticks && result == answer do throw (IO.userError "pre-pass result mismatch")
    let old := Frames.Storage.Memory.initial Frames.Vector.base typed8 (Frames.params c w n)
    let active := states x [] Frames.Cursor.budget
    unless active.length == rows.length do throw (IO.userError "the model has other states")
    match follow 0 old (active.zip views.reverse) Frames.Cursor.budget with
    | .ok k => passes := passes + k
    | .error e => throw (IO.userError e)
    total := total + rows.length
    IO.eprintln (Json.mkObj [("ok",toJson answer),("steps",toJson ticks),("digits",Json.null)]).compress
  unless (← input.getLine).isEmpty do throw (IO.userError "extra pre-pass rows")
  IO.FS.writeFile summary s!"{total} {passes}\n"
