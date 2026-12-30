import HostTypedDemandClosure

/-! Strict argument witnesses and active recursive branches for all
    decoded programs, with declaration and dispatch controls. -/
open Makoto.S1 Raw.Full Raw.Full.Goal
open WindowsMeaning.Specifications.Demands.Typed
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("definition carriers " ++ why))

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut entries := 0
  let mut argsSeen := 0
  let mut recursive := 0
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,_) := WindowsMeaning.Specifications.Demands.Typed.check bs ids | fail name
    unless p.package == name do fail "package"
    for (g,i) in p.specFns.zipIdx do
      entries := entries + 1
      argsSeen := argsSeen + g.params.length
      let some d := g.locals[0]? | fail "missing parameter"
      let wrong := {g with locals := g.locals.set 0 {d with ty := .Unit}}
      if checkRole wrong || checkRole {g with params := []} then fail "bad argument list"
      if g.recursive then
        recursive := recursive + 1
        unless name == "echo" || name == "ledger" || name == "workspace" do fail "unexpected recursive"
        let changed := {g with body := {g.body with kind := .Int "0"}}
        if recursion changed i || recursion g (i+1) then fail "recursive shape"
    IO.println s!"{name} checked declared carriers and recursive branches"
    (← IO.getStdout).flush
  unless entries == 16 && argsSeen == 33 && recursive == 3 do fail s!"coverage {entries} {argsSeen} {recursive}"
  IO.println "Checked 16 definitions, 33 arguments and 3 recursive bodies. Rejected 38 invalid edits."
