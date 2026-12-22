import Lean.Data.Json
import CounterGoals

open Makoto.S1 CoreVC.Native NativeProof CoreJson Counter
open Lean (Json toJson)

private def plain : Nat → J → Json
  | 0,_ => .null
  | n+1,.arr items => .arr (items.map (plain n)).toArray
  | _+1,.bool b => .bool b
  | _+1,.str s => .str s
  | _+1,.nat n => toJson n
  | _,_ => .null

private def row (labels : Identity.Labels) (g : Goals.Goal) : Option Json := do
  let digest ← SHA256.tagged "goal" (Identity.goalPayload labels g.statement)
  let route ← match g.selector with
    | .direct => some "direct"
    | .bounds => some "bounds"
    | .congruence => some "congruence"
    | _ => none
  return Json.mkObj [("id",.str g.name),("class",.str g.kind),("statement",.str g.statement),
    ("binders",toJson g.binders),("carriers",plain 256 (.arr g.carriers)),("claim",plain 256 g.raw),
    ("hyps",plain 256 (.arr g.hyps)),("digest",.str ("sha256:" ++ Identity.key digest)),
    ("selector",.str route),("prepared",.bool g.prepared)]

private def one (prelude : List UInt8) (out root : System.FilePath) : IO Unit := do
  let core := (← IO.FS.readBinFile (root/"core.json")).data.toList
  let some tree := Verify.parse 256 core | throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core schema")
  let some (_,block) := Aggregate.declarations p.types | throw (IO.userError "type declarations")
  let some d := SHA256.tagged "definitions" (Identity.utf8 block) | throw (IO.userError "definitions")
  let some h := SHA256.tagged "core" core | throw (IO.userError "core")
  let some gs := Goals.read 64 core | do
    for i in (List.range p.fns.length).drop 5 do
      IO.println s!"{i} {(Goals.functionGoals p 64 i).map List.length}"
    throw (IO.userError "unsupported program")
  let some rows := gs.mapM (row ⟨d,prelude,[]⟩) | throw (IO.userError "goal encoding")
  let inventory := Json.mkObj [("core",.str ("sha256:" ++ Identity.key h)),
    ("rules",toJson 2),("goals",.arr rows.toArray)]
  let dst := out/root.fileName.get!
  IO.FS.createDirAll dst
  IO.FS.writeFile (dst/"inventory.json") inventory.compress
  IO.FS.writeFile (dst/"definitions.txt") block
  IO.println s!"generated {root.fileName.get!} {gs.length}"

def main (args : List String) : IO Unit := do
  let file::out::roots := args | throw (IO.userError "prelude output core-directories ...")
  let some prelude := SHA256.tagged "prelude" (← IO.FS.readBinFile file).data.toList |
    throw (IO.userError "prelude")
  for root in roots do one prelude out root
