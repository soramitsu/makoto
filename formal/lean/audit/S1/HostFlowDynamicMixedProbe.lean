import HostFlowDynamicRoutes

/-! Partition the actual bodies on rules-two inputs. Independently
    enumerate the slots from the decoded functions and check each
    omission from the ordinary selection. -/
open Makoto.S1 HostLive StaticFlow Dynamic
open CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let [dir] := args | bad "expected Windows Core directory"
  let mut total := 0
  let mut checked := 0
  let mut published := 0
  for name in ["files","gate","crypto","tls","echo","workspace"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let observer := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".ukehi")).data.toList
    let hit := Declared.mixed bs observer
    if name == "workspace" then
      if hit.isSome then bad "accepted rules one"
      continue
    let some (d,p,_,ls) := hit | bad s!"{name} rules two"
    unless p.package == name && d.rules == 2 && d.goals.length == ls.length do
      bad s!"{name} observer"
    let routes : List (String × WindowsContracts.Route) :=
      [("files",.files),("gate",.gate),("crypto",.crypto),("tls",.tls)]
    for (label,r) in routes do
      unless Receipts.Services.supported r &&
          Receipts.Services.inspect r p == (name == label) do bad s!"{name} route {label}"
    unless Declared.listener p == (name == "echo") do bad s!"{name} listener"
    let slots := candidates p
    let due := Declared.remaining p slots
    let bodies := (List.range p.fns.length).filter fun i => p.fns[i]?.any fun f => f.body.isSome
    unless bodies == slotsOf p && due == bodies.filter (fun i => !(slots.contains i)) &&
        bodies.length == slots.length + due.length do bad s!"{name} partition"
    let expected : List Nat := if name == "echo" then [7,10,14] else []
    unless due == expected do bad s!"{name} unexpected residual slots"
    for i in slots do
      let rest := Declared.remaining p (slots.erase i)
      unless rest.contains i && rest.length == due.length+1 &&
          rest.erase i == due do bad s!"{name} omitted body"
    for i in due do
      if selection p (i::slots) then bad s!"{name} forced admission"
    if (Declared.mixed bs [0]).isSome then bad "unreadable observer"
    total := total + bodies.length
    checked := checked + slots.length
    published := published + ls.length
    IO.println s!"{name} {ls.length} questions, {slots.length} selected, outstanding {due}"
  unless total == 32 && checked == 29 && published == 419 do bad "totals"
  IO.println "Matched the four service checks and listener, refused 20 mismatched choices."
  IO.println "Checked 32 rules-two bodies, 29 removals, 3 forced admissions and 5 malformed observers."
