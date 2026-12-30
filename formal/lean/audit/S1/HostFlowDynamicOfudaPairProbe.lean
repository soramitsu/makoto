import HostFlowDynamicOfudaPair

/-! Check the extra cross-architecture premise of Ofuda.bothAt.
    Use the full Ofuda probe for each architecture's receipt replay. -/
open Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def header (root name : String) : IO Header := do
  let file ← IO.FS.readBinFile (System.FilePath.mk root / name / "ofuda")
  let some h := decode file.data.toList | bad s!"unreadable Ofuda for {name}"
  unless h.package == name do bad s!"unexpected package for {name}"
  return h

private def controls (x y : Header) : IO Unit := do
  let r::rs := y.entries | bad "empty inventory"
  if paired y x || paired x x || paired y y || paired x {y with package := y.package ++ "!"} ||
      paired x {y with family := .one} || paired x {y with entries := rs} ||
      paired x {y with entries := y.entries.reverse} then bad "invalid pair accepted"
  for edited in [{r with id := r.id ++ "!"},{r with cls := r.cls ++ "!"},
      {r with goal := 0 :: r.goal},{r with span := r.span ++ "!"}] do
    if paired x {y with entries := edited :: rs} then bad "changed public field accepted"
  IO.println "Gate refused 11 pair controls."

def main (args : List String) : IO Unit := do
  let [x64,arm] := args | bad "x64-directory arm-directory"
  let names := ["gate","codec","divrem","fill","ledger","mask","octet","pair","search",
    "transfer","workspace","crypto","files","tls","echo"]
  let mut total := 0
  for name in names do
    let left ← header x64 name
    let right ← header arm name
    unless paired left right do bad s!"failed pairing for {name}"
    total := total + left.entries.length
    if name == "gate" then controls left right
  unless total == 847 do bad "unexpected public item count"
  IO.println s!"Matched {total} obligations by ID, class, goal digest and span across {names.length} Windows pairs."
