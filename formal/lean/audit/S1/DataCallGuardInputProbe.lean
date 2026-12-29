import DataCallGuardInput

/-! Exercise the reviewed scratch entries with arbitrary read replies.
    A missing byte does not determine the following byte. -/
open Makoto.S1 Schema Raw Full Goal Calls Calls.Separation Local.Pre.StoreView
set_option autoImplicit false

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def trial (p : Program) (fid ticks depth : Nat) (input : Calls.Oracle)
    (answer : UInt8) : IO Unit := do
  let more := 4096
  let .success out := Calls.enter p fid [] ⟨ticks,depth⟩ more input | failed s!"{p.package} return"
  unless out.state.ticks == ticks && out.value == number answer.toNat .U8 do failed "wrong result"
  for (steps,stack,fuel) in [(ticks-1,depth,more),(ticks,depth-1,more),(ticks,depth,1)] do
    let .rejected .limit _ _ := Calls.enter p fid [] ⟨steps,stack⟩ fuel input | failed "wrong limit"

private def checked (file : String) (name : String) : IO Program := do
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := Guard.checkedCore bytes 8192 | failed "program refused"
  unless p.package == name do failed "package"
  return p

def main (args : List String) : IO Unit := do
  let [pair,workspace] := args | failed "expected pair and workspace"
  let p ← checked pair "pair"
  let q ← checked workspace "workspace"
  let bytes : List (Option UInt8) := [none,some 0,some 7,some 23,some 127,some 255]
  for a in bytes do
    for b in bytes do
      let input : Calls.Oracle := fun i => if i = 0 then a else if i = 1 then b else some 99
      trial p 6 20 2 input (a.getD 23 - b.getD 7)
  trial q 7 161 9 noInput 36
  IO.println "Windows scratch: 36 byte pairs, 1 recursive workspace, 111 limits."
