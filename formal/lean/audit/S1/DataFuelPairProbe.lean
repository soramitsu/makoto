import DataFuelPairComplete

/-! Check the supplied Pair bytes against the closed proof, then
    compare edge replies with native UInt8 subtraction. Include
    first-read EOF with a present second reply and the converse. -/
open Makoto.S1 Raw Full Goal
open PairRows.Reader
set_option autoImplicit false
set_option maxRecDepth 16384

private def fail {α : Type} (what : String) : IO α :=
  throw (IO.userError ("Pair reader " ++ what))

private def casesToRun : List (Option UInt8) :=
  [none,some 0,some 1,some 7,some 23,some 127,some 128,some 254,some 255]

private def suffix : Calls.Oracle := fun i => if i == 0 then some 234 else some 65

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "pair.json") | fail "expected pair.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless bytes == core do fail "changed release"
  let some p := PairRows.verify bytes | fail "package"
  let some entry := p.entry | fail "no entry"
  unless entry == 6 do fail "entry index"
  for x in casesToRun do
    for y in casesToRun do
      let input := prepend x (prepend y suffix)
      let run := fun b n => Calls.enter p entry [] b n input
      let .success out := run ⟨20,2⟩ 128 | fail "execution"
      let expected := x.getD 23 - y.getD 7
      unless out.value == number expected.toNat .U8 && out.memory.input 0 == some 234 &&
          out.memory.input 1 == some 65 do fail "answer or stream suffix"
      let .rejected .limit _ _ := run ⟨19,2⟩ 128 | fail "step limit"
      let .rejected .limit _ _ := run ⟨20,1⟩ 128 | fail "depth limit"
      let .rejected .limit _ _ := run ⟨20,2⟩ 1 | fail "driver limit"
  let .rejected .invalid 0 0 := Calls.streamedEntry (bytes ++ [48]) 6 [] ⟨32,2⟩ 128 suffix |
    fail "trailing byte"
  IO.println "Pair checked 81 reply pairs, 243 limits and a trailing byte."
