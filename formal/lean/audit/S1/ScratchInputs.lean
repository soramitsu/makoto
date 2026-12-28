import DataGoalRule
import DataBytes

/- Run on canonical Core emitted by real_goals.py. The input oracle has
   a trailing marker so a wrong read count fails even with a correct result. -/
open Makoto.S1 Schema Raw Full Goal

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

private def fixtureProgram (bytes : List UInt8) : Option Program := do
  let tree ← jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packQuick bytes))
  Schema.decode tree

private theorem fixtureProgramEq (bytes : List UInt8) : fixtureProgram bytes = decodeAll bytes := by
  simp only [fixtureProgram,decodeAll,decodeAt,packQuickEq]

private def runOne (p : Program) (entry : Nat) (stream : List (Option UInt8)) (want : UInt8) : IO Unit := do
  let marker : UInt8 := 234
  let input : Calls.Oracle := fun i => ((stream ++ [some marker])[i]?).join
  let .success out := Calls.enter p entry [] ⟨100000,256⟩ 200000 input
    | failCheck s!"{p.package} rejected {reprStr stream}"
  let .number n .U8 := out.value.kind | failCheck s!"{p.package} wrong result type"
  unless n == want.toNat && out.memory.input 0 == some marker && out.memory.input 1 == none do
    failCheck s!"{p.package} {reprStr stream} got {n}, expected {want}, or consumed wrong count"

private def controls (p : Program) (f g : Func) : IO Unit := do
  let bytes := Ty.Slice (.Int .U8)
  let permits := fun (caller target : Func) ty m n =>
    (workArg p caller target ty {whole := [], maybe := []} m (.Scratch n)).isSome
  let max := 64 * 1024 * 1024
  unless permits f g bytes .RefMut 1 && permits f g bytes .RefMut max &&
      permits {f with effects := [.Alloc]} g bytes .RefMut 8 do failCheck "allowed workspace refused"
  if permits f g bytes .RefMut 0 || permits f g bytes .RefMut (max+1) ||
      permits f g (.Slice (.Int .U16)) .RefMut 1 || permits f g bytes .Ref 1 ||
      permits f g bytes .Value 1 || permits {f with effects := []} g bytes .RefMut 1 ||
      permits f {g with body := none} bytes .RefMut 1 then failCheck "invalid workspace admitted"
  let s : Store := {locals := []}
  if (Calls.restore [] [(none,.node (.box 0) [unit])] s).isSome then failCheck "discarded a box"
  unless (Calls.restore [] [(none,Calls.scratchBytes 4)] s).isSome do failCheck "did not release bytes"

def main (args : List String) : IO Unit := do
  let [dir] := args | failCheck "usage: lean --run ScratchInputs.lean DIR_WITH_PAIR_AND_WORKSPACE_JSON"
  for file in ["pair","workspace"] do
    let path := System.FilePath.mk dir / (file ++ ".json")
    let some p := fixtureProgram (← IO.FS.readBinFile path).data.toList | failCheck file
    let some entry := p.entry | failCheck file
    let some f := p.fns[entry]? | failCheck file
    let target := if file == "pair" then "difference" else "visit"
    let some g := p.fns.find? (·.name.name == target) | failCheck target
    unless Calls.accepts handed p do failCheck "static refusal"
    controls p f g
    if file == "pair" then
      runOne p entry [none,none] 16
      for i in [:256] do
        let x := i.toUInt8
        runOne p entry [some x,none] (x - 7)
        runOne p entry [none,some x] (23 - x)
        runOne p entry [some x,some (255 - x)] (x - (255 - x))
    else
      runOne p entry [] 36
    IO.println (p.package ++ " runs, remaining input and workspace checks OK")
