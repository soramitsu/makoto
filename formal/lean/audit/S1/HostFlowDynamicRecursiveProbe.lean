import HostFlowDynamicRecursiveSearch
import DataRankedPhaseCases
import Lean.Data.Json

/-! Exercise the extended source rule on an in-memory copy of Core and
    check the unchanged Windows inputs separately. The synthetic copy
    carries no release identity, observer, validator or receipts. -/
open Makoto.S1 Raw Full HostLive StaticFlow Dynamic Declared
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Split.Plan.Generated
open Raw.Full.Goal.Ranked.Phase.Cases (schedule)
open Recursive.Search (flat)
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def span := r#"{"file":0,"hi":0,"lo":0}"#
private def expr (kind : String) (ty : String := "Bool") :=
  "{\"kind\":{" ++ kind ++ "},\"span\":" ++ span ++ ",\"ty\":\"" ++ ty ++ "\"}"
private def integer (x : String) := expr ("\"Int\":\"" ++ x ++ "\"") "MathInt"
private def application (i : String) (arg : String) :=
  expr ("\"Call\":[" ++ i ++ ",[" ++ arg ++ "]]")
private def declaration (name body : String) :=
  "{\"body\":" ++ body ++
    r#","decreases":[],"locals":[{"ghost":false,"mutable":false,"origin":{"Source":{"name":"x","shadow":0}},"span":"# ++
    span ++ r#","ty":"MathInt"}],"name":{"module":"phase","name":""# ++ name ++
    r#""},"params":[0],"public":false,"recursive":false,"requires":[],"ret":"Bool","sealed":false,"span":"# ++
    span ++ "}"
private def group (s : String) (amount : String) (loop : Bool) :=
  let x := expr "\"Local\":0" "MathInt"
  let a := expr ("\"Not\":" ++ application "1" x)
  let test := expr ("\"Binary\":[\"Gt\"," ++ x ++ "," ++ integer "0" ++ "]")
  let next := expr ("\"Binary\":[\"Sub\"," ++ x ++ "," ++ integer amount ++ "]") "MathInt"
  let b := if loop then application "0" x else
    expr ("\"If\":[" ++ test ++ "," ++ application "0" next ++ "," ++ expr "\"Bool\":true" ++ "]")
  let fns := declaration "first" a ++ "," ++ declaration "second" b
  (s.replace "\"spec_fns\":[]" ("\"spec_fns\":[" ++ fns ++ "]")).toUTF8.data.toList

private def synthetic (inputs : String) : IO Unit := do
  let text ← IO.FS.readFile (inputs ++ "/gate.json")
  let bs := group text "1" false
  let some p := Raw.Full.Goal.Subset.readCore bs | bad "generated Core did not decode"
  unless p.specFns.length == 2 && Raw.Full.Goal.Ranked.Phase.check p schedule 2 do
    bad "wrong generated equations"
  if (Split.Plan.Generated.check bs).isSome then bad "unexpected prior acceptance"
  let inferred := Raw.Full.Goal.Ranked.Phase.Search.infer p flat 2
  unless inferred.phase 0 == 1 && inferred.phase 1 == 0 do bad "unexpected minimum phase"
  let some (_,t,ids) := Recursive.Search.check bs flat 2 | bad "phase search failed on generated Core"
  unless ids.isEmpty && (bodies p).length == 4 do bad "changed function list"
  for bytes in [group text "0" false,group text "1" true] do
    let some q := Raw.Full.Goal.Subset.readCore bytes | bad "bad control encoding"
    unless q.specFns.length == 2 && (generate q).isSome do bad "control did not reach model check"
    if (Recursive.Search.check bytes flat 2).isSome then bad "accepted nondecreasing cycle"
  if (Recursive.check bs {schedule with phase := id} 2).isSome ||
      (Recursive.Search.check bs flat 1).isSome then bad "accepted reversed phase or shallow budget"
  IO.println s!"Two mutually recursive predicates, {(published t).length} public claims and four bodies. Rejected four controls."


private def readOfuda (dir : System.FilePath) : IO (String × Bytes) := do
  let file ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (file.getObjVal? "base")) | bad "invalid base"
  let profile ← IO.ofExcept (do (← (← file.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  return (profile,base)

private def replay (inputs receipts name : String) (bs : Bytes) (count : Nat) (tasks : List Nat) :
    IO Unit := do
  let observer := (← IO.FS.readBinFile (inputs ++ "/" ++ name ++ ".ukehi")).data.toList
  let dir := System.FilePath.mk receipts / name
  let (profile,base) ← readOfuda dir
  let mut rows := []
  for i in [:count] do
    rows := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rows
  rows := rows.reverse
  let some (_,p,t,ls,ids) := Recursive.verify bs observer profile base rows schedule 2 |
    bad s!"{name} failed replay"
  unless p.package == name && (published t).length == count && ls.length == count && ids == tasks do
    bad s!"changed receipt table in {name}"
  if name == "gate" then
    let verify := fun o base rows => Recursive.Search.verify bs o profile base rows flat 2
    unless (verify observer base rows).isSome do bad "failed automatic replay"
    if (verify observer base rows.reverse).isSome || (verify observer base rows.dropLast).isSome ||
        (verify observer [] rows).isSome || (verify observer.dropLast base rows).isSome then
      bad "accepted changed receipt inputs"

private def fixtures : List (String × Nat × Nat × Nat) := [
  ("gate",4,8,0), ("codec",6,52,1), ("divrem",6,42,0), ("fill",5,54,0), ("ledger",4,77,2),
  ("mask",3,11,2), ("octet",2,11,0), ("pair",2,20,0), ("search",6,53,0), ("transfer",5,28,0),
  ("workspace",3,80,0), ("crypto",4,43,0), ("files",3,16,0), ("tls",5,119,0), ("echo",16,233,0)]

def main (args : List String) : IO Unit := do
  let inputs::options := args | bad "inputs [--only package] [receipt directories...]"
  let (chosen,roots) ← match options with
    | "--only"::name::roots => pure (fixtures.filter (fun f => f.1 == name),roots)
    | ["--only"] => bad "missing package name"
    | roots => do
      synthetic inputs
      pure (fixtures,roots)
  if chosen.isEmpty then bad "unknown package"
  let mut full := 0
  let mut claims := 0
  let mut laws := 0
  for (name,bodyCount,rowCount,internalCount) in chosen do
    let bs := (← IO.FS.readBinFile (inputs ++ "/" ++ name ++ ".json")).data.toList
    let some (p,t,ids) := Recursive.Search.check bs flat 2 | bad s!"rejected {name}"
    unless p.package == name && (bodies p).length == bodyCount && t.functions.length == bodyCount &&
        (published t).length == rowCount && (extra t).length == internalCount &&
        ids == (if name == "echo" then [10] else []) do
      bad s!"changed coverage for {name}"
    for root in roots do replay inputs root name bs rowCount ids
    full := full + bodyCount
    claims := claims + rowCount
    laws := laws + internalCount
    IO.println s!"{name} checked {bodyCount} bodies, {rowCount} claims and {internalCount} laws, tasks {ids}"
    (← IO.getStdout).flush
  if chosen.length == fixtures.length then
    unless full == 74 && claims == 847 && laws == 5 do bad "unexpected totals"
  IO.println s!"Checked {full} bodies, {claims} claims and {laws} laws, replayed {claims * roots.length} receipts."
