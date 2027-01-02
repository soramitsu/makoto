import FrameRawRelease
import FrameVectorRun

/-! Evaluate the package replay on supplied release bytes. A separate
    Makoto process checks every transported request, answer and counter.
    This independent control runs outside the proof kernel. -/
open Lean Makoto.S1.ScalarHost Makoto.S1.CoreVC.Native

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

def main (args : List String) : IO Unit := do
  let [kind,preludeFile,coreFile,ofudaFile,dir] := args
    | throw (IO.userError "expected route, prelude, Core, Ofuda and evidence directory")
  let route ← match kind with
    | "entry" => pure entry
    | "structured" => pure structured
    | _ => throw (IO.userError "expected entry or structured")
  let prelude ← octets preludeFile
  let core ← octets coreFile
  let ofuda ← octets ofudaFile
  let paths ← (System.FilePath.mk dir).readDir
  let files ← paths.toList.mapM fun file => do
    return (file.fileName, ← octets file.path)
  let x : Published.Package := ⟨core,ofuda,files⟩
  let some records := Execution.run route prelude x
    | throw (IO.userError "release refused")
  if records.isEmpty then throw (IO.userError "no scalar branches for comparison")
  for r in records do
    let result := NativeProof.Frames.Vector.compute NativeProof.Frames.Raw.Pinned.actualTyped
      NativeProof.Frames.Raw.Pinned.typed8 r.cells r.weights r.columns
    unless result == some (r.ticks,r.answer) do
      throw (IO.userError "vector replay disagrees on verdict or statement count")
    let request := Json.mkObj [("op",toJson "contradiction"), ("cells",toJson r.cells),
      ("weights",toJson r.weights), ("columns",toJson r.columns)]
    let response := Json.mkObj [("ok",toJson r.answer), ("steps",toJson r.ticks), ("digits",Json.null)]
    IO.println request.compress
    IO.println response.compress
