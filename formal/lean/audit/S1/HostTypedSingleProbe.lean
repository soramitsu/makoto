import HostTypedSinglePair

/-! Exercise the two target checks in isolation on one archive from
    each rule family. Use the staged original certificates in order. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint.Passage.Frontier.ListenerSteps
open Balance.WindowsPair Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("single Windows release " ++ why))

private def checkOne (target : Single.Target) (dir : System.FilePath) (name : String)
    (expected : Nat) (doc : List UInt8) : IO Unit := do
  let (root,other) := match target with
    | .x64 => ("x86_64",Single.Target.arm64)
    | .arm64 => ("aarch64",Single.Target.x64)
  let path := dir / root / name
  let file := (← IO.FS.readBinFile (path / "ofuda")).data.toList
  let bs := (← IO.FS.readBinFile (dir / "inputs" / (name ++ ".json"))).data.toList
  let mut files := []
  for i in [:expected] do
    files := (← IO.FS.readBinFile (path / s!"{i}.cert")).data.toList :: files
  let rows := files.reverse
  let some (p,t,ids,i,_,h) := Single.check target bs doc file rows 2 108 64 | fail name
  unless p.package == name && p.entry == some i && ids.isEmpty &&
    h.header.target == Single.triple target && (Discharged.published t).length == expected do
    fail "different header"
  let a::b::rest := rows | fail "short list"
  let wrong := Single.replay other bs doc file rows p t
  if wrong.isSome then fail "other target"
  let attempt := fun d rs => (Single.replay target bs d file rs p t).isSome
  if attempt doc (a :: rest) || attempt doc (b :: a :: rest) ||
     attempt doc (a :: a :: rest) || attempt doc ((0 :: a) :: b :: rest) ||
     attempt [] rows then fail "damaged evidence or prelude"
  IO.println s!"{root} {name} checked {expected} claims and refused six edits."
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [path] := args | fail "expected paired staging directory"
  let dir := System.FilePath.mk path
  let doc := (← IO.FS.readBinFile (dir / "Prelude.lean")).data.toList
  for target in [Single.Target.x64,Single.Target.arm64] do
    checkOne target dir "octet" 11 doc
    checkOne target dir "gate" 8 doc
  IO.println "Checked four Windows releases independently."
