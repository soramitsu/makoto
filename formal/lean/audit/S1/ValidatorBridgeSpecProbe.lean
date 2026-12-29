import ValidatorBridgeSpecCases
import DataSubsetCert

/-! Run the complete E0910 model on the checked Windows packages.
    The optional export includes empty rows so the Rust comparison
    can check declarations with no edges as well. -/
open Makoto.S1 Raw.Full.Goal ValidatorBridge
set_option autoImplicit false

private def accepted (g : Graph) : Bool :=
  let transitions := 2 * g.length + g.flatten.length + 1
  Strict.noSelf g && match Stack.steps g transitions (Stack.start g) with
    | .success => true
    | _ => false

private def emit (label package : String) (g : Graph) : IO Unit := do
  for (row,i) in g.zipIdx do
    let fields := [label,package,toString i] ++ row.map toString
    IO.println (String.intercalate " " fields)

def main (args : List String) : IO Unit := do
  let (exporting,paths) := match args with
    | "--edges"::paths => (true,paths)
    | _ => (false,args)
  let mut declarations := 0
  let mut specs := 0
  let mut types := 0
  let mut refinements := 0
  let mut predicates := 0
  for path in paths do
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Subset.readCore bs | throw (IO.userError s!"noncanonical input {path}")
    let functions := Specification.graph p
    let aliases := Refinement.graph p
    unless Graphs.check p && accepted functions && accepted aliases do
      throw (IO.userError s!"declaration cycle check failed in {p.package}")
    if exporting then
      emit "lemma" p.package (Visitor.Ghost.table p)
      emit "spec" p.package functions
      emit "predicate" p.package aliases
    declarations := declarations + functions.length
    specs := specs + functions.flatten.length
    types := types + aliases.length
    refinements := refinements + (p.types.filter fun d => match d with
      | .Refine _ => true
      | _ => false).length
    predicates := predicates + aliases.flatten.length
  unless exporting do
    IO.println s!"Windows E0910: {paths.length} packages, {declarations} specification functions, {specs} specification edges"
    IO.println s!"Refinement dependencies: {types} type slots, {refinements} refinement definition, {predicates} predicate edges"
