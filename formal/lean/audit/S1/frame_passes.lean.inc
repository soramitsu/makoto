import FrameRawPinned
import FrameVectorReadAliases
import FrameVectorReadReplay

/-! The exact requests used by the ordinary interpreter comparison.
    The diagnostic Rust copy writes pre-pass rows on its error stream.
    Output the same rows on stdout and the results on stderr. -/
open Lean NativeProof NativeProof.Frames
open NativeProof.Frames.Storage.Memory NativeProof.Frames.Raw.Pinned
set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let [file,observed] := args | throw (IO.userError "expected requests and Rust observations")
  let input ← IO.FS.Handle.mk observed .read
  for line in ← IO.FS.lines file do
    let json ← IO.ofExcept (Json.parse line)
    unless (← IO.ofExcept (json.getObjValAs? String "op")) == "contradiction" do
      throw (IO.userError "unexpected kernel entry")
    let c : List Nat ← IO.ofExcept (json.getObjValAs? _ "cells")
    let w : List Nat ← IO.ofExcept (json.getObjValAs? _ "weights")
    let n : Nat ← IO.ofExcept (json.getObjValAs? _ "columns")
    let x := initial Frames.Vector.base typed8 (Frames.params c w n)
    let some (rows,ticks,answer) :=
        Frames.Vector.Trace.collect Frames.Vector.available actualTyped Frames.Cursor.budget x []
      | throw (IO.userError "vector trace did not return a Boolean")
    let mut recorded := []
    for row in rows do
      let raw ← IO.ofExcept (Json.parse (← input.getLine))
      let supplied : List Nat ← IO.ofExcept (fromJson? raw)
      recorded := supplied :: recorded
      let some view := Frames.Vector.Readback.decode supplied
        | throw (IO.userError "unreadable pre-pass row")
      unless view.ticks < ticks && !view.frames.isEmpty do
        throw (IO.userError "invalid pre-pass state")
      for edit in [supplied ++ [0],supplied.dropLast] do
        if (Frames.Vector.Readback.decode edit).isSome then
          throw (IO.userError "accepted an extended or truncated pre-pass row")
      IO.println row
    let some (steps,result) := Frames.Vector.Readback.invoke actualTyped typed8 c w n recorded.reverse
      | throw (IO.userError "pre-pass replay failed")
    unless steps == ticks && result == answer do throw (IO.userError "pre-pass result mismatch")
    IO.eprintln (Json.mkObj [("ok",toJson answer),("steps",toJson ticks),("digits",Json.null)]).compress
  unless (← input.getLine).isEmpty do throw (IO.userError "extra pre-pass rows")
