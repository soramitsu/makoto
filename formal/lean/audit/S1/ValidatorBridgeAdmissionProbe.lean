import ValidatorBridgeAdmissionRun

/-! Run with or without decoded Core input paths. Counts are functions
    with bodies, not packages or verified source obligations. -/
open Makoto.S1 Makoto.S1.Raw Makoto.S1.Raw.Full
open Makoto.S1.ValidatorBridge.Flow.Joins
open Makoto.S1.ValidatorBridge.Flow.Joins.Admission
open Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Examples
set_option autoImplicit false

private def requireCheck (caption : String) (test : Bool) : IO Unit := do
  unless test do throw (IO.userError s!"admission control failed: {caption}")

private def controls : IO Unit := do
  requireCheck "measure" (Static.accepts missing && acceptsAt missing 32 &&
    !Admission.accepts missing 32 && Admission.accepts (test [noMeasure,finish] true) 32)
  requireCheck "nested measure" (!measured (testFn hidden) hidden)
  requireCheck "declaration" (Static.accepts twice && acceptsAt twice 32 &&
    !Admission.accepts twice 32 && Admission.accepts (test [declare 1,update,finish]) 32)
  requireCheck "conditional" (Admission.accepts separate 32 && acceptsAt oneBranch 32 &&
    !Admission.accepts oneBranch 32)
  requireCheck "back edge" (acceptsAt carry 32 && !Admission.accepts carry 32)
  requireCheck "nested control" (Admission.accepts (Cases.examplePkg 0) 32 &&
    !Admission.accepts (Cases.examplePkg 0) 1)
  requireCheck "recursive local" (!Static.function recursivePkg recursiveFn &&
    !Admission.accepts recursivePkg 32 && !Static.bounded recursivePkg 64 (.Struct 0) &&
    !Static.bounded recursivePkg 128 (.Struct 0) && Static.bounded recursivePkg 3 (.Option (.Box .Bool)))
  requireCheck "recursive result" (!Static.function forwardPkg forward &&
    match enter forwardPkg 5 [chain 20] ⟨1,1⟩ 1 with
    | .success out => same out.value (chain 20) && out.state.ticks == 1 && out.memory.ids.isEmpty
    | _ => false)
  requireCheck "recursive cutoff" (match enter forwardPkg 5 [chain 21] ⟨10000,10000⟩ 10000 with
    | .rejected .invalid 0 0 => true
    | _ => false)
  IO.println "Admission controls passed"

private def checkFile (path : String) : IO Unit := do
  let some p := Raw.decode (← IO.FS.readBinFile path).data.toList |
    throw (IO.userError s!"invalid Core: {path}")
  let mut bodies := 0
  let mut base := 0
  let mut joins := 0
  let mut passes := 0
  for f in p.fns do
    let some code := f.body | continue
    bodies := bodies + 1
    let ordinary := Static.function p f
    let joined := functionAt p f 4096
    let added := Admission.function p f 4096
    if ordinary then base := base + 1
    if joined then joins := joins + 1
    if added then passes := passes + 1
    if added && !ordinary then
      throw (IO.userError s!"unexpected admission: {path} {f.name.modName}::{f.name.name}")
    if joined && !added then
      let why := if measured f code then "slot" else "measure"
      IO.println s!"{p.package} {f.name.modName}::{f.name.name} {why}"
  IO.println s!"{p.package}: {bodies} bodies, {base} static, {joins} joined, {passes} admitted"

def main (args : List String) : IO Unit := do
  controls
  args.forM checkFile
