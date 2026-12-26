import DataPackageFiles

/-! Propose raw questions and packed matrices for independent kernel checking. -/
open Makoto.S1 Raw Full Goal Cert NativeProof
deriving instance Repr for RawGround.Infix, RawGround.Unary, RawGround.Kind, RawGround.Form,
  RawGround.Raw, BinderRead.Kind, Question

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [folder] := args | fail "expected a receipt folder"
  let path := System.FilePath.mk folder
  let read := fun name => do return (← IO.FS.readBinFile (path / name)).data.toList
  let some p := Raw.decode (← read "core.json") | fail "Core"
  for (f,i) in p.fns.zipIdx do
    if f.body.isSome then
      let some gs := goals p f | fail "goals"
      for (g,j) in gs.zipIdx do
        let some (false,c) := Package.fromFile (← read s!"{i}.{j}.cert") g | fail "direct file"
        let some q := question c.ids c.keep c.depth g | fail "question"
        let some (width,rs) := quickRows q c.depth c.hints c.fuel | fail "rows"
        let some ms := MixedReceipt.pack width rs | fail "pack"
        IO.println s!"{i} {j} {g.binders.length}"
        IO.println ((repr q).pretty 1000000)
        IO.println ((repr (ms.map fun m => m.map fun r => r.map (·.toInt))).pretty 1000000)
