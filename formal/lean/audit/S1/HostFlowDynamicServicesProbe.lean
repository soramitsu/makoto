import HostFlowDynamicServices

/-! The four service execution gates and the stronger condition
    excluding the extra allocators. No receipt is read here. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def routes : List (String × WindowsContracts.Route × Nat) :=
  [("files",.files,3),("gate",.gate,4),("crypto",.crypto,4),("tls",.tls,5)]

private def bad {α : Type} (name why : String) : IO α :=
  throw (IO.userError (name ++ " " ++ why))

def main (paths : List String) : IO Unit := do
  let [dir] := paths | throw (IO.userError "expected a directory with Windows Core programs")
  let mut bodies := 0
  let mut wrong := 0
  for (name,route,count) in routes do
    let bs := (← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".json")).data.toList
    let some p := Dynamic.service bs route | bad name "service gate"
    let slots := Dynamic.slotsOf p
    unless p.package == name && slots == List.range' 5 count && selection p slots do
      bad name "whole selection"
    bodies := bodies + slots.length
    let some f := p.fns[0]? | bad name "missing initial declaration"
    for op in [HeapOp.BoxTryNew,.VecTryReserve] do
      let fake := {f with intrinsic := some (.Heap op),body := none}
      let q := {p with fns := p.fns ++ [fake]}
      unless HostReserve.Bridge.declarations q && !HostReserve.Bridge.absent q do
        bad name "allocator declaration indistinguishable from absence"
    for (other,r,_) in routes do
      if name != other then
        if (Dynamic.service bs r).isSome then bad name "unexpected service"
        wrong := wrong + 1
    if (Dynamic.service bs .heap).isSome then bad name "unsupported route"
    IO.println s!"{name} {slots.length} bodies"
  let echo := (← IO.FS.readBinFile (dir ++ "/echo.json")).data.toList
  for (_,route,_) in routes do
    if (Dynamic.service echo route).isSome then bad "echo" "unexpected service"
  unless bodies == 16 && wrong == 12 do bad "Windows" "totals"
  IO.println "Checked 16 service bodies. Refused 8 allocator declarations, 12 mismatches, 4 unsupported routes and 4 Echo routes."
