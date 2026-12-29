import ValidatorBridgeCopyCases
import DataSubsetCert

/-! Compare Copy decisions on each local and return type. Flipping
    struct flags exercises the lookup separately from type formation. -/
open Makoto.S1 Raw.Full.Goal ValidatorBridge.Linearity.Copy
set_option autoImplicit false

private def indices (p : Schema.Program) (types : List Schema.Ty) : List Nat :=
  (types.zipIdx.filterMap fun (t,i) => if check p t then some i else none).reverse

private def emit (family package : String) (i : Nat) (row : List Nat) : IO Unit :=
  IO.println (String.intercalate " " ([family,package,toString i] ++ row.map toString))

def main (args : List String) : IO Unit := do
  let (exporting,paths) := match args with
    | "--rows" :: rest => (true,rest)
    | _ => (false,args)
  let mut positions := 0
  let mut original := 0
  let mut edited := 0
  let mut changed := 0
  for path in paths do
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Subset.readCore bs | throw (IO.userError path)
    unless formed p do throw (IO.userError s!"Copy formation in {p.package}")
    let altered := {p with types := p.types.map fun
      | .Struct d => .Struct {d with copy := !d.copy}
      | other => other}
    for (f,i) in p.fns.zipIdx do
      let ts := f.locals.map (·.ty) ++ [f.ret]
      let first := indices p ts
      let second := indices altered ts
      positions := positions + ts.length
      original := original + first.length
      edited := edited + second.length
      changed := changed + (ts.filter fun t => check p t != check altered t).length
      if exporting then
        emit "copy" p.package i first
        emit "flipped" p.package i second
  unless exporting do
    IO.println s!"Windows E0901: {paths.length} tables, {positions} local and return types, {original} Copy"
    IO.println s!"Flipped struct flags: {edited} Copy, {changed} changed positions"
