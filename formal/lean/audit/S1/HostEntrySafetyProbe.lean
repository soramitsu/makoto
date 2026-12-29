import DataCallGuardFlowExamples
import HostEntrySafety
import DataCallGuardSwap

/-! Verify a chosen machine and the exact entry slots for each reviewed
    Windows Core. A changed selection always goes back through the checker. -/
open Makoto.S1 Schema Raw Full EntrySafety Calls.Separation.Local.Pre.StoreView
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def controls : IO Unit := do
  let bytes := Guard.Swap.wire .correct
  if (verify bytes 8 .guarded true).isNone ||
      (verify (Guard.Swap.wire .negated) 8 .guarded true).isNone then failed "valid guard"
  for mode in [Guard.Swap.Variant.duplicate,.negatedDuplicate] do
    if (verify (Guard.Swap.wire mode) 8 .guarded false).isSome then failed "unchecked branch"
  if (verify bytes 3 .guarded false).isSome then failed "incomplete scan"
  for bad in [bytes.dropLast,bytes ++ [32]] do
    if (verify bad 8 .guarded false).isSome then
      failed "changed Core"
  for mode in [Guard.Flow.Edit.keep,.fresh,.stale,.side,.back,.wrong] do
    let p := Guard.Flow.exampleCore true false 2 mode
    let wire := Guard.Nested.wire p
    let safe := mode == .keep || mode == .fresh
    if Guard.verify p 24 || (verify wire 24 .guarded true).isSome != safe then failed "two pairs"
  let fresh := Guard.Nested.wire (Guard.Flow.exampleCore true false 2 .fresh)
  if (verify fresh 4 .guarded false).isSome then failed "short comparison scan"
  IO.println "Four guarded programs passed. Refused two duplicate sites, four stale or misdirected comparisons, two short scans and two wire edits."

private def hostSet (name : String) : Option (List Nat × List Nat) :=
  match name with
  | "gate" => some ([5,6,7,8],[5,8])
  | "files" => some ([5,6,7],[5,6])
  | "echo" => some ([5,6,8,9,11,12,13,15,16,17,18,19,20],[6,15,16,17])
  | "tls" => some ([5,6,7,8,9],[5,6,7,8])
  | "crypto" => some ([5,6,7,8],[5,6,7])
  | _ => none

private def trial (file : String) : IO Unit := do
  let some name := (System.FilePath.mk file).fileStem | failed "missing name"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some (slots,required) := hostSet name | do
    let some p := verify bytes 8192 .guarded true | failed s!"guarded {name}"
    unless p.package == name && covered p .guarded do failed "guarded identity"
    IO.println s!"{name} guarded {entries p .guarded}"
    return
  let choice := Choice.host slots
  let full := name != "echo"
  let some p := verify bytes 8192 choice full | failed s!"host {name}"
  unless p.package == name && covered p choice == full && !EntrySafety.accepts p 8192 .guarded do
    failed "host identity or route"
  for bad in [[],slots ++ slots,0::slots,p.fns.length::slots] do
    if EntrySafety.accepts p 8192 (.host bad) then failed "invalid entry"
  for j in required do
    unless slots.contains j && !EntrySafety.accepts p 8192 (.host (slots.erase j)) do
      failed "missing callee"
  if name == "gate" then
    for bad in [bytes.dropLast,bytes ++ [32]] do
      if (verify bad 8192 choice false).isSome then failed "changed host Core"
  if !full then
    if (verify bytes 8192 choice true).isSome then failed "subset reported as whole"
    unless (bodies p).filter (fun i => !slots.contains i) == [7,10,14] do failed "omissions"
    for j in [7,10,14] do
      if EntrySafety.accepts p 8192 (.host (j::slots)) then failed "unchecked Echo body"
  IO.println s!"{name} host {entries p choice}"

def main (files : List String) : IO Unit := do
  controls
  for file in files do trial file
