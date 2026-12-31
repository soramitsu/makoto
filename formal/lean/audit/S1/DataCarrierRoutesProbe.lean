import DataCarrierWindows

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
  for name in inputNames do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some (p,t,ids,fid,_) := Carriers.Live.windows bs | failed s!"{name} undecided"
    unless p.package == name && p.entry == some fid &&
        ids == (if name == "echo" then [10] else []) do failed s!"{name} entry"
    let wrong := if name == "echo" then Coverage.Transcript.Route.ordinary .gate else .parent
    if attempt bs wrong || attempt bs (.ordinary .heap) then failed s!"{name} wrong route"
    if (Carriers.Live.windows (bs ++ [0])).isSome then failed s!"{name} trailing bytes"
    if name == "transfer" then
      if (hint name).isSome then failed "unexpected transfer route"
      let some text := String.fromUTF8? bs.toByteArray | failed "transfer encoding"
      let changed := (text.replace "\"Int\":\"7\"" "\"Int\":\"6\"").toUTF8.data.toList
      let some (q,u,_) := Carriers.Live.inspect changed Generated.Recursive.Search.flat 2 64
        | failed "changed transfer did not regenerate"
      unless q.package == name && (published u).length == (published t).length do
        failed "different transfer packet shape"
      if (Carriers.Live.windows changed).isSome then failed "false transfer example"
      if (Carriers.Live.windows (bs.take (bs.length / 2))).isSome then failed "truncated"
    total := total + (published t).length
    positions := positions + (Carriers.rows t).length
    task := task + ids.length
    IO.println s!"{name} {(published t).length} public, {(Carriers.rows t).length} typed, tasks {ids}"
    (← IO.getStdout).flush
  unless total == 847 && positions == 852 && task == 1 do failed "incomplete"
  IO.println s!"Core only, {total} public, {positions} typed, {task} task entries."
