import HostGrantedRelease
import Lean.Data.Json

/-! Replay every answer from the released Echo archive. Compare
    ownership through both fork outcomes and all worker interleavings.
    Keep the service and receipt identical while dropping one clone
    or one worker retirement from the projection. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Entry.Dispatch.Rules.Levels.Coverage.Projected
open SharedHeap.Schedule.Lifetime
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def absent (clone : Bool) (slot : Nat) :
    Sweep.Policy (Node emptyObs) Raw.Full.Value :=
  {Grant.policy with changes := fun r z =>
    (Grant.changes r z).filter fun
      | .clone _ dst => !clone || dst != slot
      | .drop src => clone || src != slot
      | _ => true}

def main (args : List String) : IO Unit := do
  let [file,rootDir] := args | bad "expected released Core and Echo evidence directory"
  let bs := (← IO.FS.readBinFile file).data.toList
  let dir := System.FilePath.mk rootDir
  let doc ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (doc.getObjVal? "base")) | bad "invalid base"
  let profile ← IO.ofExcept (do
    (← (← doc.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  let count := ((← dir.readDir).filter fun item => item.fileName.endsWith ".cert").size
  unless count == 233 do bad "unexpected receipt count"
  let mut certs := []
  for i in [:count] do
    certs := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: certs
  let pick := fun (_ : HostReserve.VC.Input) => grant
  let run := fun rows => Grant.release bs profile base rows 2 108 pick 57 19 12 2
  let some (p,_,s) := run certs.reverse | bad "renewal replay"
  IO.println "Echo grants replayed 233 claims, both allocations and every schedule through dispatch 12."
  (← IO.getStdout).flush
  let d := Grant.installed p pick 57 19
  let q := s.first.before
  let stale := fun n => Grant.stale p root.budget d n q
  unless stale 7 && !stale 8 do bad "first stale ledger"
  let check := fun policy n extra =>
    Grant.check p root.budget d policy n (Tasks.initial 10 q) (Grant.fresh extra)
  if check Grant.policy 8 0 || check Grant.policy 11 1 then bad "missing worker space"
  for slot in [18,19] do
    if check (absent true slot) 8 2 then bad "missing clone"
    if check (absent false slot) 11 2 then bad "missing worker drop"
  if (run certs.tail.reverse).isSome then bad "missing last answer"
  IO.println "Rejected stale accounting at dispatch 8, two short inventories, two missing clones, two missing worker drops and one omitted receipt."
