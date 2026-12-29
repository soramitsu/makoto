import FrameRawRecords

/-! Print each proof input and its checked verdict for independent
    comparison with a fresh run of the Rust interpreter. -/
open Lean NativeProof NativeProof.Frames NativeProof.Frames.Observed

def main : IO Unit := do
  for r in trials do
    let request := Json.mkObj [("op",toJson "contradiction"), ("cells",toJson r.cells),
      ("weights",toJson r.weights), ("columns",toJson r.columns)]
    let response := Json.mkObj [("ok",toJson r.answer), ("steps",toJson r.ticks), ("digits",Json.null)]
    IO.println request.compress
    IO.println response.compress
