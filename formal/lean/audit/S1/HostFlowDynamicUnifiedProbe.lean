import HostFlowDynamicUnified
import Lean.Data.Json

/-! Recheck the unfiltered validator frames, question bytes and
    ordered certificates on a single Core. The archive identity
    and matching build are checked by the Windows receipt audit. -/
open Makoto.S1 Raw Full HostLive StaticFlow Dynamic Declared
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open NativeProof EvidenceReplay
open ValidatorBridge.Flow.Joins.Interprocedural.Service (externals)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def readOfuda (dir : System.FilePath) : IO (String × Bytes) := do
  let file ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (file.getObjVal? "base")) | bad "invalid base"
  let profile ← IO.ofExcept (do (← (← file.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  return (profile,base)

private def bytes (xs : List String) := (String.join xs).toUTF8.data

def main (args : List String) : IO Unit := do
  let validatorDir::inputs::receipts::packs := args | bad "validator inputs receipts packages"
  let data ← IO.FS.readBinFile (System.FilePath.mk validatorDir / "ordered.rows")
  let some text := String.fromUTF8? data | bad "validator encoding"
  let lines : List String := (text.splitOn "\n").dropLast.map (· ++ "\n")
  unless bytes lines == data.data && !packs.isEmpty && decide packs.Nodup do bad "invalid inputs"
  let mut questions := 0
  let mut observations := 0
  let mut bodies := 0
  for name in packs do
    let core := (← IO.FS.readBinFile (inputs ++ "/" ++ name ++ ".json")).data.toList
    let other := (← IO.FS.readBinFile (validatorDir ++ "/" ++ name ++ ".json")).data.toList
    unless core == other do bad "Core changed between audits"
    let observer := (← IO.FS.readBinFile (inputs ++ "/" ++ name ++ ".ukehi")).data.toList
    let some doc := Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText.decode observer | bad "question document"
    let dir := System.FilePath.mk receipts / name
    let (profile,base) ← readOfuda dir
    let mut rows := []
    for i in [:doc.goals.length] do
      rows := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rows
    rows := rows.reverse
    let records := lines.filter (·.startsWith s!"[\"{name}\",")
    let verify := Split.Plan.Unified.verify externals core 256
    let some (p,frames,tasks) := verify (bytes records) observer profile base rows |
      bad s!"{name} failed unified verification"
    unless p.package == name && frames.map ValidatorBridge.Flow.Joins.Replay.Frame.slot == slotsOf p do
      bad "unexpected body order"
    unless tasks == (if name == "echo" then [10] else []) do bad "wrong pending tasks"
    if name == "gate" then
      if (verify (bytes records) observer profile base rows.reverse).isSome ||
          (verify (bytes records.dropLast) observer profile base rows).isSome ||
          (verify (bytes records) observer profile [] rows).isSome ||
          (verify (bytes records) observer.dropLast profile base rows).isSome then
        bad "accepted altered input"
    bodies := bodies + frames.length
    questions := questions + rows.length
    observations := observations + records.length
    IO.println s!"{name} checked {frames.length} bodies, {records.length} observations, {rows.length} receipts, tasks {tasks}"
    (← IO.getStdout).flush
  if packs.length == 5 then
    unless bodies == 32 && questions == 419 && observations == 933 do bad "changed totals"
