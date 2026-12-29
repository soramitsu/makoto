import EchoBoundaries
import HostReadyInputs

open Makoto.S1 HostLive HostLive.Samples StaticFlow
set_option autoImplicit false

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless EchoProgram.boundaries bytes do failCase "inconsistent lock or poll"
  if EchoProgram.boundaries (bytes ++ [32]) then failCase "noncanonical input"
  IO.println "Echo questions, lock callback, counter window and poll use one program."
