import FrameRawRecords
import FrameVectorRun

/-! Print each proof input and its checked verdict for independent
    comparison with a fresh run of the Makoto interpreter. -/
open Lean NativeProof NativeProof.Frames NativeProof.Frames.Observed

def main : IO Unit := do
  for r in trials do
    let result := NativeProof.Frames.Vector.compute NativeProof.Frames.Raw.Pinned.actualTyped
      NativeProof.Frames.Raw.Pinned.typed8 r.cells r.weights r.columns
    unless result == some (r.ticks,r.answer) do
      throw (IO.userError "vector replay disagrees on verdict or statement count")
    let request := Json.mkObj [("op",toJson "contradiction"), ("cells",toJson r.cells),
      ("weights",toJson r.weights), ("columns",toJson r.columns)]
    let response := Json.mkObj [("ok",toJson r.answer), ("steps",toJson r.ticks), ("digits",Json.null)]
    IO.println request.compress
    IO.println response.compress
