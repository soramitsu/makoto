import HostTypedMeaningContracts

/-! Check executable contracts independently of generated claim order
    and evidence. Use the same task indices as the paired release. -/
open Makoto.S1 Raw.Full.Goal WindowsMeaning
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Execution contracts " ++ why))

private def casesOf : List (String × Nat) :=
  [("codec",6),("crypto",4),("divrem",6),("echo",16),("files",3),("fill",5),("gate",4),
   ("ledger",4),("mask",3),("octet",2),("pair",2),("search",6),("tls",5),("transfer",5),
   ("workspace",3)]

private def edits (p : Schema.Program) (r : Table) (ids : List Nat) (i : Nat) : IO Unit := do
  let some f := p.fns[i]? | bad "missing executable"
  let some c := f.ensures.find? (fun c => !Execution.neutral c.prop) | bad "no application"
  if Execution.scan p r (i::ids) then bad "arbitrary final store"
  let mutate (h : Schema.Func) := Execution.scan {p with fns := p.fns.set i h} r ids
  if mutate {f with requires := c :: f.requires} then bad "reused as input guard"
  let wrong := {c.prop with kind := Schema.SpecKind.Call 0 []}
  if mutate {f with ensures := [{c with prop := wrong}]} then bad "missing arguments"
  if mutate {f with ensures := [{c with prop := {c.prop with kind := .Coerce wrong}}]} then
    bad "hidden application"
  if mutate {f with params := []} then bad "missing loan or index"

def main (args : List String) : IO Unit := do
  let [inputs] := args | bad "inputs"
  let mut count := 0
  let mut pre := 0
  let mut post := 0
  let mut changed := 0
  for (name,n) in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,r) := Execution.check bs ids | bad name
    let fns := p.fns.filter (·.body.isSome)
    unless p.package == name && fns.length == n do bad "function count"
    match r with
    | .sum => edits p r ids 8
    | .service => edits p r ids 17
    | .total =>
      edits p r ids 6
      let some f := p.fns[6]? | bad "no visit"
      if Execution.scan {p with fns := p.fns.set 6 {f with requires := []}} r ids then
        bad "missing precondition"
      if Execution.scan p r [5] then bad "changed accumulation slot"
    | .acyclic => if name == "files" && (Execution.check bs.dropLast ids).isSome then bad "truncated"
    for f in fns do
      count := count + 1
      pre := pre + f.requires.length
      post := post + f.ensures.length
      if r ≠ .acyclic then
        changed := changed + (f.ensures.filter (fun c => !Execution.neutral c.prop)).length
    IO.println s!"{name} checked {n} executable functions"
    (← IO.getStdout).flush
  unless count == 74 && pre == 13 && post == 72 && changed == 4 do bad "coverage"
  IO.println "Checked 74 executable functions, 13 preconditions, 72 postconditions and 4 guarded clauses. Rejected 18 controls."
