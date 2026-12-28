import GateRawTyped
import DataBytes

/-! Run alongside GateRawProbe on the very same bytes. Exercise each
    type and each ghost flag independently, including the callee. -/
open Makoto.S1 Schema Raw.Full GateRaw
set_option autoImplicit false

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

private def rejectChanges (f : Func) (accepted : Func → Bool) : IO Nat := do
  let mut count := 0
  for (d,i) in f.locals.zipIdx do
    if accepted {f with locals := f.locals.set i {d with ty := .Unit}} then
      failCheck s!"{f.name.name} accepted a changed type at local {i}"
    if accepted {f with locals := f.locals.set i {d with ghost := true}} then
      failCheck s!"{f.name.name} accepted a ghost local at {i}"
    count := count + 2
  return count

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCheck "invalid Core"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCheck "noncanonical Core"
  let some p := Schema.decode tree | failCheck "malformed program"
  let some f := p.fns[5]? | failCheck "missing draw"
  let some g := p.fns[8]? | failCheck "missing predicate"
  unless p.package == "gate" && f.name.modName == "main" && f.name.name == "draw" &&
      g.name.modName == "selection" && g.name.name == "accepts" && GateRaw.Typed.layout f g do
    failCheck "different draw or predicate declaration"
  let some s := Calls.prepare p f [] | failCheck "draw has no entry activation"
  unless Calls.shape p (Calls.boot f 5 s ⟨0,2⟩) do failCheck "untyped initial store"
  let mainCount ← rejectChanges f fun changed => GateRaw.Typed.layout changed g
  let predCount ← rejectChanges g fun changed => GateRaw.Typed.layout f changed
  unless mainCount == 20 && predCount == 4 do failCheck "unexpected declaration sizes"
  IO.println "gate: 12 typed locals and 24 declaration refusals OK"
