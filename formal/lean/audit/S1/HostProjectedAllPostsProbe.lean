import HostProjectedAllPostsPackage

open Makoto.S1 Raw.Full HostReserve.Projected
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  let mut bodies := 0
  let mut clauses := 0
  let mut options := 0
  let mut fields := 0
  let mut publicRows := 0
  for name in ["codec","crypto","divrem","files","fill","gate","ledger","mask",
      "octet","pair","search","tls","transfer","workspace","echo"] do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some (p,t,ids,fid,_) := AllPosts.verify bs | failed s!"{name} failed source check"
    unless p.package == name && p.entry == some fid &&
        ids == (if name == "echo" then [10] else []) do failed s!"{name} entry"
    let before := bodies
    let initial := clauses
    for (f,i) in p.fns.zipIdx do
      if f.body.isSome && !f.ensures.isEmpty then
        let [(j,row)] := t.functions.filter (fun item => item.1 == i)
          | failed s!"{name} {i} body position"
        if ids.contains j then failed s!"{name} pending {j}"
        bodies := bodies + 1
        clauses := clauses + f.ensures.length
        publicRows := publicRows + (Discharged.publicBody (j,row)).length
        if (f.requires.all fun c => Goal.WindowsMeaning.Refinements.ordinary c.prop) &&
            (OptionCases.questions p i f).isSome then
          options := options + 1
        else
          unless name == "echo" && [5,13,15,16].contains j && Fields.clauses p f do
            failed s!"unexpected projected body {name} {j}"
          fields := fields + 1
    if bodies == before then failed s!"{name} no bodies"
    IO.println s!"{name} {bodies-before} bodies, {clauses-initial} postconditions."
    (← IO.getStdout).flush
  unless bodies == 30 && clauses == 72 && options == 26 && fields == 4 do failed "coverage"
  IO.println s!"15 Core inputs, {bodies} bodies, {clauses} postconditions, {publicRows} public body rows."
  IO.println s!"{options} exact contract prefixes and {fields} projected field checks."
