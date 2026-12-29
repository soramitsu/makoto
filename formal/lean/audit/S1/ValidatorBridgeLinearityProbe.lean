import ValidatorBridgeDiscardCases
import DataSubsetCert

/-! Compare all local and return types, then repeat after setting every
    struct's linear flag. Edited tables exercise component traversal only.
    The original records also exercise the discard check. -/
open Makoto.S1 Raw.Full.Goal ValidatorBridge.Linearity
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
  let mut records := 0
  for path in paths do
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Subset.readCore bs | throw (IO.userError path)
    let altered := {p with types := p.types.map fun
      | .Struct d => .Struct {d with linear := true}
      | other => other}
    for (f,i) in p.fns.zipIdx do
      let ts := f.locals.map (·.ty) ++ [f.ret]
      let first := indices p ts
      let second := indices altered ts
      positions := positions + ts.length
      original := original + first.length
      edited := edited + second.length
      if exporting then
        emit "linear" p.package i first
        emit "marked" p.package i second
      if (payload f).isSome then
        unless admits p f do throw (IO.userError s!"linear discard at {p.package} {i}")
        records := records + 1
  unless exporting do
    IO.println s!"Windows E0925: {positions} local and return types, {original} linear, {records} discard records"
    IO.println s!"Marked structs: {positions} repeated type checks, {edited} linear"
