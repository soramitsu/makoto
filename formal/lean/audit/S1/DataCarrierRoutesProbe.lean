import WindowsAllLaunches

open Makoto.S1 Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Carriers.Live
set_option autoImplicit false
set_option maxRecDepth 8192

private def inputNames := ["transfer","codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","workspace"]

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "inputs directory"
  let mut total := 0
  let mut positions := 0
  let mut task := 0
  let mut direct := 0
  let mut tests := 0
  let mut mains := 0
  let mut retried := 0
  let mut ordinary := 0
  let mut posts := 0
  let mut clauses := 0
  for name in inputNames do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some (p,t,ids,fid,_,audit) := WindowsSource.Launch.Program.check bs | failed s!"{name} undecided"
    unless p.package == name && p.entry == some fid &&
        ids == (if name == "echo" then [10] else []) do failed s!"{name} entry"
    for (f,i) in WindowsSource.Launch.entries p ids fid do
      if f.test then tests := tests + 1
      if i == fid then
        mains := mains + 1
        if f.mayDiverge then retried := retried + 1
        unless f.mayDiverge == (name == "gate") do failed "entry termination mode"
    unless audit.omitted == (if name == "echo" then [7,10,14] else []) do
      failed s!"{name} omitted body"
    direct := direct + audit.ids.length
    if WindowsSource.Supported p t [fid,fid] fid then failed s!"{name} repeated task"
    for (f,_) in HostReserve.Projected.OrdinaryBodies.ordinary p ids do
      ordinary := ordinary + 1
      if !f.ensures.isEmpty then posts := posts + 1
      clauses := clauses + f.ensures.length
    let wrong := if name == "echo" then Coverage.Transcript.Route.ordinary .gate else .parent
    if attempt bs wrong || attempt bs (.ordinary .heap) then failed s!"{name} wrong route"
    if (WindowsSource.verify (bs ++ [0])).isSome then failed s!"{name} trailing bytes"
    if name == "transfer" then
      if (hint name).isSome then failed "unexpected transfer route"
      let some text := String.fromUTF8? bs.toByteArray | failed "transfer encoding"
      let changed := (text.replace "\"Int\":\"7\"" "\"Int\":\"6\"").toUTF8.data.toList
      let some (q,u,_) := Carriers.Live.inspect changed Generated.Recursive.Search.flat 2 64
        | failed "changed transfer did not regenerate"
      unless q.package == name && (published u).length == (published t).length do
        failed "different transfer packet shape"
      unless (WindowsSource.translate changed).isSome do failed "false example must reach proof search"
      if (WindowsSource.verify changed).isSome then failed "false transfer example"
      if (WindowsSource.verify (bs.take (bs.length / 2))).isSome then failed "truncated"
    total := total + (published t).length
    positions := positions + (Carriers.rows t).length
    task := task + ids.length
    IO.println s!"{name} {(published t).length} public, {(Carriers.rows t).length} typed, tasks {ids}"
    (← IO.getStdout).flush
  unless total == 847 && positions == 852 && task == 1 do failed "incomplete"
  unless mains == 14 && retried == 1 && tests == 19 do failed "launch coverage"
  IO.println s!"{mains - retried} total entries, {retried} retrying entry, {tests} tests."
  unless direct == 71 do failed "entry validation"
  IO.println s!"{direct} bodies in direct call tables, 3 handled separately in Echo."
  unless ordinary == 73 && posts == 30 && clauses == 72 do failed "body coverage"
  IO.println s!"{ordinary} ordinary bodies, {posts} with postconditions, {clauses} clauses."
  IO.println s!"Core only, {total} public, {positions} typed, {task} task entries."
