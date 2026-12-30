import HostMixedShutdownJointRestartCore
import Lean.Data.Json

/-! Exercise source replay from released Core and ordinal proof files.
    No observed question table is opened. Release identities and
    operator signatures are verified by the separate archive checks. -/
open Makoto.S1 Raw Full HostLive StaticFlow Dynamic Declared
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def readOfuda (dir : System.FilePath) : IO (String × Bytes) := do
  let file ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (file.getObjVal? "base")) |
    throw (IO.userError "invalid base")
  let profile ← IO.ofExcept (do (← (← file.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  return (profile,base)

def main (args : List String) : IO Unit := do
  let inputs :: receipts :: packs := args | bad "inputs receipts packages"
  if packs.isEmpty then bad "expected at least one package"
  for name in packs do
    let bs := (← IO.FS.readBinFile (inputs ++ "/" ++ name ++ ".json")).data.toList
    let dir := System.FilePath.mk receipts / name
    let (profile,base) ← readOfuda dir
    let count := ((← dir.readDir).filter fun item => item.fileName.endsWith ".cert").size
    let mut rs := []
    for i in [:count] do
      rs := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rs
    let rows := rs.reverse
    let some (p,t,ids) := Split.Plan.Generated.replay bs profile base rows |
      bad s!"{name} failed direct source replay"
    let claims := published t
    unless p.package == name && claims.length == count &&
        ids == (if name == "echo" then [10] else []) &&
        (ids.isEmpty || Coverage.Transcript.entryShape p) do bad s!"{name} plan mismatch"
    if ids == [10] then
      unless Coverage.Transcript.Startup.check p && CellStep.Mutex.Accept.Continuous.Duration.layout p &&
          CellStep.Mutex.Accept.Continuous.Duration.clearEntry p do bad "listener and worker layout"
      if Coverage.Transcript.entryShape {p with entry := none} ||
          Coverage.Transcript.Startup.check {p with fns := p.fns.take 10} ||
          CellStep.Mutex.Accept.Continuous.Duration.clearEntry {p with fns := p.fns.take 14} then
        bad "accepted a missing entry, listener or worker"
    let g :: _ := claims | bad "no public claims"
    let raw :: _ := rows | bad "no public witnesses"
    let test := Split.Plan.Generated.rowsPass p profile base
    let first := Split.Plan.Generated.replayClaim p
    if test [] [g] || test [raw] [] || first profile base [] g ||
        first (profile ++ "!") base raw g || first profile (0::base) raw g then
      bad s!"{name} accepted a broken input"
    IO.println s!"{name} replayed {count} witnesses and {(extra t).length} call laws, pending {ids}, five controls"
