import DataCallRun
import DataBytes

/- Replay every input branch of the octet and escape Core entries extracted
   by real_goals.py. The final two responses as observed by the caller
   distinguish over-reading from stopping after the requested byte(s). -/
open Makoto.S1 Schema Raw Full

private def failed {α : Type} (s : String) : IO α := throw (IO.userError s)

private def runOne (p : Program) (entry : Nat) (stream : List (Option UInt8)) (want : UInt8) : IO Unit := do
  let marker : UInt8 := 234
  let source : Calls.Oracle := fun i => ((stream ++ [some marker])[i]?).join
  let .success out := Calls.enter p entry [] ⟨100000,256⟩ 200000 source
    | failed s!"{p.package} rejected {reprStr stream}"
  let .number n .U8 := out.value.kind | failed s!"{p.package} wrong result type"
  unless n == want.toNat && out.memory.input 0 == some marker && out.memory.input 1 == none do
    failed s!"{p.package} {reprStr stream} got {n}, expected {want}, or consumed wrong count"

def main (args : List String) : IO Unit := do
  let [dir] := args | failed "usage: lean --run ReadInputs.lean DIR_WITH_OCTET_AND_ESCAPE_JSON"
  for file in ["octet","escape"] do
    let some p := decodeAll (← IO.FS.readBinFile (System.FilePath.mk dir / (file ++ ".json"))).data.toList | failed file
    let some entry := p.entry | failed file
    if file == "octet" then
      runOne p entry [none] 77
      for i in [:256] do runOne p entry [some i.toUInt8] (i.toUInt8 + 1)
    else
      runOne p entry [none] 255
      runOne p entry [some 125,none] 254
      for i in [:256] do
        if i != 125 then runOne p entry [some i.toUInt8] i.toUInt8
        runOne p entry [some 125,some i.toUInt8] (i.toUInt8 ^^^ 32)
    IO.println (p.package ++ " all values and remaining input OK")
