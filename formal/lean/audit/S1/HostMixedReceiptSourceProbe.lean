import HostMixedReceiptByLabel
import HostMixedReceiptServiceSource

/-! Exercise the source checks on paired Core and observer bytes.
    This probe has no receipt input. Answers to the public questions
    remain hypotheses of the source theorems. The ordinary route
    justifies execution from those answers and its static checks.
    The four host routes also require independent execution checks.
    Echo retains its separate scheduler obligations. -/
open Makoto.S1
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def regular := ["codec","divrem","fill","ledger","mask",
  "octet","pair","search","transfer","workspace"]

private def route : String → Option WindowsContracts.Route
  | "files" => some .files
  | "gate" => some .gate
  | "crypto" => some .crypto
  | "tls" => some .tls
  | _ => none

private def bad {α : Type} (name why : String) : IO α :=
  throw (IO.userError (name ++ " " ++ why))

def main (paths : List String) : IO Unit := do
  let [dir] := paths | throw (IO.userError "expected a directory of Core and observer inputs")
  let mut ordinaryRows := 0
  let mut privateRows := 0
  let mut hosts := 0
  let mut tables := 0
  let mut bodyCount := 0
  let mut wrong := (← IO.FS.readBinFile (dir ++ "/workspace.ukehi")).data.toList
  for name in regular ++ ["files","gate","crypto","tls","echo"] do
    let core := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let raw ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".ukehi")
    let obs := raw.data.toList
    let ordinary := Receipts.ByLabel.inspect core obs
    if regular.contains name then
      let some (d,p,t,ls) := ordinary | bad name "ordinary source check"
      unless p.package == name && d.rules == 1 && d.goals.length == ls.length do
        bad name "inconsistent ordinary table"
      let laws := Discharged.extra t
      let expected := if name == "codec" then 1 else if ["mask","ledger"].contains name then 2 else 0
      unless laws.length == expected do bad name "unexpected internal law count"
      for law in laws do
        if Raw.Full.Goal.Laws.accepts p {law with claim := .prop false} then
          bad name "accepted false internal law"
      if (Receipts.ByLabel.inspect (core ++ [10]) obs).isSome ||
          (Receipts.ByLabel.inspect core (obs ++ [10])).isSome ||
          (Receipts.ByLabel.inspect core wrong).isSome then
        bad name "accepted changed Core or observer"
      if name == "codec" && (Receipts.ServiceAnswers.inspect core obs).isSome then
        bad name "accepted a rules-one service table"
      ordinaryRows := ordinaryRows + ls.length
      privateRows := privateRows + laws.length
      wrong := obs
      continue
    if ordinary.isSome then bad name "accepted service as an ordinary package"
    let some (d,p,t,ls) := Receipts.ServiceAnswers.inspect core obs | bad name "service table"
    let some text := String.fromUTF8? raw | bad name "invalid observer encoding"
    let some q := d.goals.head? | bad name "unexpected empty table"
    let changed := (text.replace q.key.id (q.key.id ++ "z")).toUTF8.data.toList
    if changed == obs || (Receipts.ServiceAnswers.inspect core changed).isSome then
      bad name "accepted a changed identifier"
    unless Receipts.Table.localChecks p t && (Discharged.extra t).isEmpty &&
        p.package == name && d.goals.length == ls.length do
      bad name "inconsistent service terms"
    tables := tables + ls.length
    if name == "echo" then
      if Receipts.Services.permits .gate d p then bad name "accepted Echo on the Gate route"
      continue
    let some r := route name | bad name "missing host route"
    let other : WindowsContracts.Route := if name == "gate" then .tls else .gate
    unless (Receipts.ServiceSource.inspect core obs r).isSome do
      bad name "missing execution check"
    if Receipts.Services.permits .heap d p || Receipts.Services.permits other d p ||
        Receipts.Services.permits r {d with rules := 1} p ||
        Receipts.Services.permits r d {p with fns := []} then
      bad name "accepted changed route, rules or erased functions"
    hosts := hosts + ls.length
    bodyCount := bodyCount + t.functions.length
  unless ordinaryRows == 428 && privateRows == 5 && hosts == 186 && bodyCount == 16 &&
      tables == 419 do throw (IO.userError "wrong source coverage")
  IO.println "Checked 428 ordinary identifiers and 5 internal laws across ten packages."
  IO.println "Checked 419 service identifiers, including 186 on four host routes with 16 bodies."
  IO.println "Rejected changed inputs, identifiers, internal laws, routes, rules and function tables."
