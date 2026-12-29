import FrameReceiptExecution

/-! Read untrusted observations from the ordinary Rust replay hook.
    Keep every numeric word in exact arithmetic and check its width
    before constructing a fixed-width value. -/
open Lean NativeProof Makoto.S1.ScalarHost Makoto.S1.CoreVC.Native

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def word (j : Json) : Except String Nat := do
  let n ← j.getNat?
  unless n < 2^64 do throw "word outside u64"
  return n

private def words (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.mapM word

private def call (j : Json) : Except String Intake.Invocation := do
  unless (← (← j.getObjVal? "op").getStr?) == "contradiction" do throw "wrong entry"
  return ⟨← words (← j.getObjVal? "cells"), ← words (← j.getObjVal? "weights"),
      ← word (← j.getObjVal? "columns")⟩

private def observation (kernel : Json) (text : String) : Except String Intake.Record := do
  let j ← Json.parse text
  unless (← j.getObjVal? "kernel") == kernel do throw "wrong interpreter Core"
  unless (← (← j.getObjVal? "selector").getStr?) == "direct" do throw "unsupported selector"
  let id ← (← j.getObjVal? "id").getStr?
  let ws ← (← (← j.getObjVal? "weights").getArr?).toList.mapM fun row => do
    return (← words row).map (BitVec.ofNat 64)
  let calls ← (← (← j.getObjVal? "calls").getArr?).toList.mapM call
  return ⟨id,ws,calls⟩

private def controls (route : Route) (prelude : EvidenceReplay.Bytes)
    (x : Published.Package) (os : List Intake.Record) : IO Unit := do
  let some packet := Makoto.S1.ScalarHost.inspect route prelude x
    | throw (IO.userError "invalid package")
  let head :: tail := os | throw (IO.userError "empty receipt trace")
  let first :: more := head.calls | throw (IO.userError "empty call trace")
  let changed := { first with cells := first.cells ++ [0] }
  let edits : List (List Intake.Record) := [tail,os ++ [head],
    { head with id := head.id ++ "!" } :: tail,
    { head with weights := head.weights ++ [[]] } :: tail,
    { head with calls := more } :: tail,
    { head with calls := head.calls ++ [first] } :: tail,
    { head with calls := changed :: more } :: tail,
    { head with calls := {first with columns := first.columns + 1} :: more } :: tail,
    { head with calls := {first with weights := first.weights ++ [0]} :: more } :: tail]
  let mutations := match tail with
    | [] => edits
    | second :: rest => (second :: head :: rest) :: edits
  for edit in mutations do
    if (Intake.compareAll route.suggest packet.base packet.goals packet.receipts edit).isSome then
      throw (IO.userError "accepted altered observation")
  IO.eprintln s!"Refused {mutations.length} altered external traces."

def main (args : List String) : IO Unit := do
  let [kind,base,dir,count,kernelFile] := args
    | throw (IO.userError "expected route, release, observations, count and Core")
  let route ← match kind with
    | "entry" => pure entry
    | "structured" => pure structured
    | _ => throw (IO.userError "expected entry or structured")
  let some size := count.toNat? | throw (IO.userError "invalid count")
  let root := System.FilePath.mk base
  let prelude ← octets (root / "prelude")
  let core ← octets (root / "core")
  let ofuda ← octets (root / "ofuda")
  let files ← (← (root / "evidence").readDir).toList.mapM fun file => do
    return (file.fileName, ← octets file.path)
  let x : Published.Package := ⟨core,ofuda,files⟩
  let kernel ← IO.ofExcept (Json.parse (← IO.FS.readFile kernelFile))
  let traces := System.FilePath.mk dir
  unless (← traces.readDir).size == size do throw (IO.userError "wrong observation count")
  let os ← (List.range size).mapM fun i => do
    IO.ofExcept (observation kernel (← IO.FS.readFile (traces / s!"{i}.json")))
  let some records := Intake.replay route prelude x os
    | throw (IO.userError "receipt or callback comparison failed")
  if records.isEmpty then throw (IO.userError "no arithmetic calls")
  controls route prelude x os
  for r in records do
    let request := Json.mkObj [("op",toJson "contradiction"), ("cells",toJson r.cells),
      ("weights",toJson r.weights), ("columns",toJson r.columns)]
    let response := Json.mkObj [("ok",toJson r.answer), ("steps",toJson r.ticks), ("digits",Json.null)]
    IO.println request.compress
    IO.println response.compress
