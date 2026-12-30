import DataFuelOctet

/-! Exercise the current Octet bytes and each possible completed
    first read. The enlarged file list tests execution on a distinct
    Core input. The receipt theorem applies only to the original. -/
open Makoto.S1 Schema Raw Full Goal Cert
set_option autoImplicit false
set_option maxRecDepth 16384

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def input (x : Option UInt8) : Calls.Oracle
  | 0 => x
  | _ => some 99

private def check (x : Option UInt8) (out : Calls.Result) : IO Unit := do
  let .success result := out | fail "execution"
  let expected := match x with
    | none => 77
    | some byte => (byte+1).toNat
  unless result.value == number expected .U8 && result.memory.input 0 == some 99 do
    fail "answer or stream suffix"

private def allInputs (p : Program) : IO Unit := do
  for x in none :: (List.range 256).map (fun i => some (UInt8.ofNat i)) do
    let ticks := if x.isNone then 9 else if x == some 255 then 12 else 7
    let run := fun b n => Calls.enter p 6 [] b n (input x)
    let answer := run ⟨ticks,2⟩ 128
    check x answer
    let .rejected .limit _ _ := run ⟨ticks-1,2⟩ 128 | fail "step limit"
    let .rejected .limit _ _ := run ⟨ticks,2⟩ 1 | fail "driver limit"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "octet.json") | fail "expected octet.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  unless bytes == Octet.core do fail "changed release"
  let some p := Subset.readCore bytes | fail "Core"
  allInputs p
  let more := (List.range 256).map fun i => s!"x{i}"
  let extended := {p with files := p.files ++ more}
  let some (n,x) := Windows.CoreBytes.encode 64 (Schema.encode extended) | fail "reconstruct"
  let changed := Steps.unpack n x
  let some q := Subset.readCore changed | fail "larger file list"
  unless q.files.length == 258 do fail "file table"
  for first in [(none : Option UInt8),some 42,some 255] do
    let .rejected .invalid 0 0 := Calls.entry changed 6 [] ⟨32,2⟩ 128 (input first) |
      fail "old limit"
    check first (Calls.streamedEntry changed 6 [] ⟨32,2⟩ 128 (input first))
  let .rejected .invalid 0 0 := Calls.streamedEntry (bytes ++ [48]) 6 [] ⟨32,2⟩ 128 Calls.noInput |
    fail "trailing byte"
  IO.println "Octet checked 257 replies and 514 limits. Three calls recovered on the larger file table."
