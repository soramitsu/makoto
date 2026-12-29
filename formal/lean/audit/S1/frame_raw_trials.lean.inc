import FrameRawPinned

/-! Generate matching calls and observations for the Rust audit adapter.
    These comparisons are executable controls. No theorem depends on them. -/
open Lean NativeProof NativeProof.Frames NativeProof.Frames.Raw
open NativeProof.Frames.Raw.Pinned

private def trials : List (List Nat × List Nat × Nat) :=
  [([],[],1), ([1,1,0],[1],1), ([0,1,0],[1],1), ([1,1,1],[1],1),
   ([0,1,1],[1],1), ([1,1,0],[65536],1), ([2,1,0],[1],1),
   ([1,1],[1],1), ([1,1,0],[1],0), ([1,1,0],[0],1),
   ([1,1,0,0,1,0,0,0,0,1,1,0],[1,1],2),
   ([1,1,0,0,1,0,0,0,0,0,0,0],[1,1],2)]

def main : IO Unit := do
  for (cells,weights,cols) in trials do
    let start := Storage.start typed8 (params cells weights cols)
    let some (ticks,answer) := Raw.verdict actualTyped Cursor.budget start
      | throw (IO.userError "pinned frame driver did not return a Boolean")
    let request := Json.mkObj [("op",toJson "contradiction"), ("cells",toJson cells),
      ("weights",toJson weights), ("columns",toJson cols)]
    let response := Json.mkObj [("ok",toJson answer), ("steps",toJson ticks), ("digits",Json.null)]
    IO.println request.compress
    IO.println response.compress
