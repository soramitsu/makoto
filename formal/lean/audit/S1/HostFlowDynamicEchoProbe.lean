import HostFlowDynamicEchoCheck
import HostFlowDynamicSelection

/-! Match the host selection against the independent entrant table,
    including the nonempty witnesses checked by Echo.inspect. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := Dynamic.Echo.inspect bytes | bad "Echo host gates"
  let all := Dynamic.slotsOf p
  let slots := Dynamic.Echo.slots
  let checked := Dynamic.candidates p
  let skipped := all.filter fun i => !slots.contains i
  unless p.package == "echo" && all == List.range' 5 16 &&
      slots.length == 13 && checked.length == 13 &&
      checked.all slots.contains && slots.all checked.contains &&
      skipped == [7,10,14] do bad "unexpected Echo coverage"
  for i in skipped do
    if selection p (i::slots) then bad "extra body admitted"
  let some f := p.fns[10]? | bad "missing parent"
  let altered := {p with fns := p.fns.set 10 {f with body := none}}
  if HostReserve.VC.Package.Echo.Parent.check altered then bad "missing parent accepted"
  for i in slots do
    let some g := p.fns[i]? | bad "missing entry"
    let q := {p with fns := p.fns.set i {g with body := none}}
    if HostReserve.VC.Package.Echo.Entrants.test q i then bad "missing ordinary body accepted"
  IO.println s!"Echo ordinary entries {checked}. Rejected 3 extra slots, 13 missing bodies and the missing parent."
