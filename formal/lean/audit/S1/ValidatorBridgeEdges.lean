import ValidatorBridge
import DataSubsetCert

/-! Export the checked function targets, including direct recursion,
    for the independent Rust validator comparison. -/
open Makoto.S1 Raw.Full.Goal ValidatorBridge
set_option autoImplicit false

def main (args : List String) : IO Unit := do
  for path in args do
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Subset.readCore bs | throw (IO.userError path)
    unless check p do throw (IO.userError s!"cycle in {p.package}")
    for (row,i) in (graph p).zipIdx do
      for j in row do
        IO.println s!"{p.package} {i} {j}"
