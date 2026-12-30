import HostFlowDynamicSelection

/-! Compare static host selection with independent ordinary derivation
    across every original Windows body. This exercises the checks that
    precede the source implications. No public answers are assumed here
    to have been proved by the probe. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow
open CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def regular : List (String × Nat) :=
  [("codec",6),("divrem",6),("fill",5),("ledger",4),("mask",3),("octet",2),
   ("pair",2),("search",6),("transfer",5),("workspace",3)]

private def services : List (String × Nat) :=
  [("files",3),("gate",4),("crypto",4),("tls",5),("echo",16)]

private def exclusions : String → List Nat
  | "octet" | "pair" => [6]
  | "workspace" => [7]
  | "echo" => [7,10,14]
  | _ => []

private def failCase {α : Type} (name msg : String) : IO α :=
  throw (IO.userError (name ++ " " ++ msg))

def main (paths : List String) : IO Unit := do
  let [dir] := paths | throw (IO.userError "expected a directory with Core and observer inputs")
  let mut ordinary := 0
  let mut host := 0
  let mut both := 0
  let mut full := 0
  let mut refused := 0
  for (name,count) in regular ++ services do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some (p,slots) := Dynamic.inspect bs false | failCase name "selection"
    let ids := Dynamic.slotsOf p
    let omitted := exclusions name
    unless p.package == name && ids == List.range' 5 count &&
        slots == ids.filter (fun i => !omitted.contains i) do
      failCase name "selection inventory"
    unless (Dynamic.inspect bs true).isSome == omitted.isEmpty do
      failCase name "whole package"
    if omitted.isEmpty then full := full + 1
    for i in omitted do
      if selection p (i::slots) then failCase name "refused body passed"
      refused := refused + 1
    if selection p (p.fns.length::slots) || selection p [] then
      failCase name "unexpected out-of-range or empty selection"
    host := host + slots.length
    if regular.contains (name,count) then
      let obs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".ukehi")).data.toList
      let some (d,q,_,_) := Receipts.ByLabel.inspect bs obs | failCase name "ordinary source"
      unless d.rules == 1 && q.package == name && Dynamic.slotsOf q == ids do
        failCase name "ordinary body inventory"
      ordinary := ordinary + ids.length
      both := both + slots.length
    IO.println s!"{name} selected {slots.length}/{count}, omitted {omitted}"
  unless ordinary == 42 && host == 68 && both == 39 && full == 11 && refused == 6 do
    failCase "Windows" "wrong body totals"
  IO.println s!"Host {host}/74 with {full} whole packages, ordinary {ordinary}/42, overlap {both}, union {host+ordinary-both}/74."
  IO.println "Rejected 6 omitted bodies, 4 incomplete whole packages, 15 empty and 15 out-of-range selections."
