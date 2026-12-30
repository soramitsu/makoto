import HostFlowDynamicAutomaticReplay
import Lean.Data.Json

/-! Exercise search on an in-memory copy of Gate Core carrying a
    synthetic specification component. Replay the unchanged archive
    samples separately, using Core and positional witnesses only. -/
open Makoto.S1 Raw Full HostLive StaticFlow Dynamic Declared
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Split.Plan.Generated
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def span := r#"{"file":0,"hi":0,"lo":0}"#
private def expr (kind : String) (ty : String := "Bool") :=
  "{\"kind\":{" ++ kind ++ "},\"span\":" ++ span ++ ",\"ty\":\"" ++ ty ++ "\"}"
private def integer (x : String) := expr ("\"Int\":\"" ++ x ++ "\"") "MathInt"
private def callNode (i : String) (args : List String) :=
  expr ("\"Call\":[" ++ i ++ ",[" ++ String.intercalate "," args ++ "]]")
private def param (name : String) :=
  r#"{"ghost":false,"mutable":false,"origin":{"Source":{"name":""# ++ name ++
    r#"","shadow":0}},"span":"# ++ span ++ r#","ty":"MathInt"}"#
private def declaration (name body : String) (pair : Bool) :=
  let locals := if pair then param "x" ++ "," ++ param "y" else param "x"
  let args := if pair then "0,1" else "0"
  "{\"body\":" ++ body ++ r#","decreases":[],"locals":["# ++ locals ++
    r#"],"name":{"module":"phase","name":""# ++ name ++ r#""},"params":["# ++ args ++
    r#"],"public":false,"recursive":false,"requires":[],"ret":"Bool","sealed":false,"span":"# ++
    span ++ "}"

/-- first(x,y) = !second(y,x)
    second(x,y) = if y > 0 then first(y-1,x) else base(0)
    base(x) = true -/
private def group (s : String) (op amount : String) (swap conflict : Bool) :=
  let x := expr "\"Local\":0" "MathInt"
  let y := expr "\"Local\":1" "MathInt"
  let a := expr ("\"Not\":" ++ callNode "1" (if swap then [y,x] else [x,y]))
  let test := expr ("\"Binary\":[\"" ++ op ++ "\"," ++ y ++ "," ++ integer "0" ++ "]")
  let next := expr ("\"Binary\":[\"Sub\"," ++ y ++ "," ++ integer amount ++ "]") "MathInt"
  let b := expr ("\"If\":[" ++ test ++ "," ++ callNode "0" [next,x] ++ "," ++
      callNode "2" [integer "0"] ++ "]")
  let c := if conflict then callNode "0" [x,x] else expr "\"Bool\":true"
  let fns := String.intercalate "," [declaration "first" a true,declaration "second" b true,
    declaration "base" c false]
  (s.replace "\"spec_fns\":[]" ("\"spec_fns\":[" ++ fns ++ "]")).toUTF8.data.toList

private def synthetic (inputs : String) : IO Unit := do
  let text ← IO.FS.readFile (inputs ++ "/gate.json")
  let bs := group text "Gt" "1" true false
  let some p := Raw.Full.Goal.Subset.readCore bs | bad "generated Core did not decode"
  let g := Raw.Full.Goal.Ranked.Phase.Synthesis.grid p
  let trials := Raw.Full.Goal.Ranked.Phase.Synthesis.count g
  unless trials == 108 do bad "changed choice count"
  let some j := Raw.Full.Goal.Ranked.Phase.Synthesis.discover p 2 trials | bad "no valid assignment"
  let v := Raw.Full.Goal.Ranked.Phase.Synthesis.plan g j
  let u := Raw.Full.Goal.Ranked.Phase.Search.infer p v 2
  let ids := [0,1,2]
  unless j == 20 && ids.map v.level == [1,1,0] && ids.map v.key == [0,1,0] &&
      ids.map u.phase == [1,0,0] do bad s!"unexpected successful trial {j}"
  let some (_,t,pendingIds) := Automatic.check bs 2 (j+1) | bad "failed automatic source check"
  unless pendingIds.isEmpty && t.functions.length == 4 && (published t).length == 8 do
    bad "changed source table"
  if (Automatic.check bs 2 j).isSome || (Automatic.check bs 1 trials).isSome ||
      (Recursive.Search.check bs Recursive.Search.flat 2).isSome ||
      (Recursive.Search.check bs {v with level := fun _ => 0} 2).isSome ||
      (Recursive.Search.check bs {v with key := fun _ => 0} 2).isSome ||
      (Automatic.check (bs ++ [10]) 2 trials).isSome then bad "accepted insufficient plan or bad bytes"
  for changed in [group text "Gt" "0" true false,group text "Gt" "-1" true false,
      group text "Ge" "1" true false,group text "Gt" "1" false false,
      group text "Gt" "1" true true] do
    let some q := Raw.Full.Goal.Subset.readCore changed | bad "undecodable control"
    unless (generate q).isSome && Raw.Full.Goal.Ranked.Phase.Synthesis.count
        (Raw.Full.Goal.Ranked.Phase.Synthesis.grid q) == trials do bad "unreachable search control"
    if (Automatic.check changed 2 trials).isSome then bad "invalid recursion admitted"
  IO.println "Inferred levels [1,1,0], parameters [0,1,0], phases [1,0,0] on trial 21 of 108."
  IO.println "Eight public claims and four bodies. Six plan or byte controls and five changed groups refused."

private def readOfuda (dir : System.FilePath) : IO (String × Bytes) := do
  let file ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "ofuda")))
  let some base := EvidenceRead.digest (← IO.ofExcept (file.getObjVal? "base")) | bad "invalid base"
  let profile ← IO.ofExcept (do (← (← file.getObjVal? "toolchain").getObjVal? "saniwa_profile").getStr?)
  return (profile,base)

private def direct (receipts name : String) (bs : Bytes) (claims : Nat) (ids : List Nat) :
    IO Unit := do
  let dir := System.FilePath.mk receipts / name
  let (profile,base) ← readOfuda dir
  let count := ((← dir.readDir).filter fun item => item.fileName.endsWith ".cert").size
  unless count == claims do bad "unexpected row count"
  let mut rs := []
  for i in [:count] do
    rs := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rs
  let rows := rs.reverse
  let some (p,t,tasks) := Automatic.replay bs profile base rows 2 108 | bad s!"failed {name}"
  unless p.package == name && (published t).length == claims && tasks == ids do
    bad "wrong terminal table"
  if name == "gate" then
    let replay := fun key bytes data => Automatic.replay bs key bytes data 2 108
    if (replay profile base rows.dropLast).isSome || (replay profile base (rows ++ [[]])).isSome ||
        (replay profile base ([]::rows.drop 1)).isSome || (replay (profile ++ "!") base rows).isSome ||
        (replay profile (0::base) rows).isSome then bad "accepted malformed proof data"

private def fixtures : List (String × Nat × Nat × Nat) := [
  ("gate",4,8,0), ("codec",6,52,1), ("divrem",6,42,0), ("fill",5,54,0), ("ledger",4,77,2),
  ("mask",3,11,2), ("octet",2,11,0), ("pair",2,20,0), ("search",6,53,0), ("transfer",5,28,0),
  ("workspace",3,80,0), ("crypto",4,43,0), ("files",3,16,0), ("tls",5,119,0), ("echo",16,233,0)]

def main (args : List String) : IO Unit := do
  let inputs::opts := args | bad "inputs [--only package] [receipt directories...]"
  let (chosen,roots) ← match opts with
    | "--only"::name::roots => pure (fixtures.filter (fun f => f.1 == name),roots)
    | ["--only"] => bad "missing package name"
    | roots => do
      synthetic inputs
      pure (fixtures,roots)
  if chosen.isEmpty then bad "unknown package"
  let mut bodyTotal := 0
  let mut claimTotal := 0
  let mut lawTotal := 0
  for (name,bodyCount,rowCount,internalCount) in chosen do
    let bs := (← IO.FS.readBinFile (inputs ++ "/" ++ name ++ ".json")).data.toList
    let some (p,t,ids) := Automatic.check bs 2 108 | bad s!"rejected {name}"
    unless p.package == name && (bodies p).length == bodyCount && t.functions.length == bodyCount &&
        (published t).length == rowCount && (extra t).length == internalCount &&
        ids == (if name == "echo" then [10] else []) do bad s!"changed coverage for {name}"
    for root in roots do direct root name bs rowCount ids
    bodyTotal := bodyTotal + bodyCount
    claimTotal := claimTotal + rowCount
    lawTotal := lawTotal + internalCount
    IO.println s!"{name} checked {bodyCount} bodies, {rowCount} claims and {internalCount} laws, tasks {ids}"
    (← IO.getStdout).flush
  if chosen.length == fixtures.length then
    unless bodyTotal == 74 && claimTotal == 847 && lawTotal == 5 do bad "unexpected totals"
  IO.println s!"Checked {bodyTotal} bodies, {claimTotal} claims and {lawTotal} laws, replayed {claimTotal * roots.length} witnesses."
