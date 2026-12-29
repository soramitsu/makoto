import FrameRawPinned
import FrameVectorTrace

/-! The exact requests used by the ordinary interpreter comparison.
    The diagnostic Rust copy writes pre-pass rows on its error stream.
    Output the same rows on stdout and the results on stderr. -/
open Lean NativeProof NativeProof.Frames
open NativeProof.Frames.Storage.Memory NativeProof.Frames.Raw.Pinned
set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a requests file")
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
    rows.forM IO.println
    IO.eprintln (Json.mkObj [("ok",toJson answer),("steps",toJson ticks),("digits",Json.null)]).compress
