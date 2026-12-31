import HostSettlementReleased
import Lean.Data.Json

/-! Load the positional witnesses of a released Echo archive. Check
    the second setup denial using the same Core and driver as the
    scheduler probe. An incomplete evidence stream must fail. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (inputsAt emptyObs)
open Entry.Dispatch.Rules.Levels.Coverage.Projected
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [file,root] := args | bad "expected released Core and Echo evidence directory"
  let bs := (← IO.FS.readBinFile file).data.toList
  let dir := System.FilePath.mk root
  let doc ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (doc.getObjVal? "base")) | bad "invalid base"
  let profile ← IO.ofExcept (do
    (← (← doc.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  let count := ((← dir.readDir).filter fun item => item.fileName.endsWith ".cert").size
  unless count == 233 do bad "unexpected receipt count"
  let mut certs := []
  for i in [:count] do
    certs := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: certs
  let some p := EchoLock.decode bs | bad "entry"
  let o : Heap.Oracle := (· == 0)
  let a := Entry.Transcript.input o (inputsAt 1)
  let driver := Mutex.Accept.Race.system p a.tape o
  let rest := Constructor.Echo.choices p {driver with dispatch := fun _ => .fault .invalid}
  let inspect := fun rows => Entry.Dispatch.Rules.Levels.Coverage.Projected.release bs profile base rows a rest 38
  let some _ := inspect certs.reverse | bad "replay or request"
  IO.println "Replayed 233 Echo claims and the bounded second denial."
  (← IO.getStdout).flush
  if (inspect certs.tail.reverse).isSome then bad "missing last receipt"
  IO.println "Rejected the incomplete evidence stream."
