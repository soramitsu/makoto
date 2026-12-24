import CoreVCMixedMachine
import CoreVCNativeKernel

/-! This is an interpreter exercise, separate from the kernel proofs. -/
open Makoto.S1.CoreVC.Native

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

def main (args : List String) : IO Unit := do
  let dir :: names := args | throw (IO.userError "expected release directory and evidence names")
  let root := System.FilePath.mk dir
  let prelude ← octets (root / "Prelude.lean")
  let core ← octets (root / "core.json")
  let manifest ← octets (root / "arith.ofuda")
  let fs ← names.mapM fun (name : String) => do
    return (name,← octets (root / "arith.evidence" / name))
  let check := MixedEntry.check Example.kernel
  let pkg : Published.Package := ⟨core,manifest,fs⟩
  let (key,payload)::(_,other)::rest := fs | throw (IO.userError "expected two receipts")
  unless check prelude pkg && check prelude {pkg with files := fs.reverse} do
    throw (IO.userError "original release refused")
  let wrong := (key,other) :: fs.tail
  let damaged := (key,payload ++ [0]) :: fs.tail
  let edits : List Published.Package := [
    {pkg with files := fs.tail},
    {pkg with files := fs ++ [(key,payload)]},
    {pkg with files := wrong},
    {pkg with files := damaged},
    {pkg with files := (key,payload)::(key,other)::rest},
    {pkg with core := core ++ [0]},
    {pkg with ofuda := manifest.drop 1}]
  for edit in edits do
    if check prelude edit then throw (IO.userError "accepted a changed release")
  if check (prelude ++ [0]) pkg then throw (IO.userError "accepted a changed Prelude")
  IO.println "Two orders accepted and eight changed releases refused."

  let some tree := Verify.parse 256 pkg.core | throw (IO.userError "parse")
  let some p := Makoto.S1.Schema.decode tree | throw (IO.userError "decode")
  let some i := p.entry | throw (IO.userError "entry")
  let some f := p.fns[i]? | throw (IO.userError "caller")
  let some raw := f.body | throw (IO.userError "body")
  let some cs := Entry.program f | throw (IO.userError "entry commands")
  unless cs.length == 5 do throw (IO.userError "unexpected command count")
  for run in [Makoto.S1.CoreVC.Calls.Mixed.dispatch p 32 300,Makoto.S1.CoreVC.Calls.Mixed.direct p 32 300] do
    let some t := Makoto.S1.CoreVC.Calls.Mixed.execute run f 300 32 raw.dropLast (Makoto.S1.Bridge.initial []) |
       throw (IO.userError "entry did not finish")
    unless [t 0,t 1,t 2,t 3] == [some 9,some 9,some 255,some 255] do throw (IO.userError "wrong final state")
    let some [a,b] := MixedEntry.events run f cs (Makoto.S1.Bridge.initial []) | throw (IO.userError "wrong events")
    unless [a.target,b.target] == [5,5] && [a.args,b.args] == [[9],[255]] && [a.value,b.value] == [9,255] do
      throw (IO.userError "wrong invocation or call result")
  IO.println "Both entry interpreters returned [9, 9, 255, 255]. Both traces contain count(9) = 9 and count(255) = 255."

  let mut conf : Machine.Config := ⟨[.block f raw.dropLast],Makoto.S1.Bridge.initial []⟩
  let mut pending : List (Nat × List Int) := []
  let mut pushes := 0
  let mut peak := 0
  let mut steps := 0
  for _ in [:1000000] do
    if conf.stack.isEmpty then break
    let some (l,next) := Machine.step p conf | throw (IO.userError "stuck on a nonterminal stack")
    match l with
    | .silent => pure ()
    | .push i xs =>
      pending := (i,xs) :: pending
      pushes := pushes + 1
      peak := max peak pending.length
    | .pop e =>
      unless pending.head? == some (e.target,e.args) do throw (IO.userError "mismatched call")
      pending := pending.tail
    steps := steps + 1
    conf := next
  unless conf.stack.isEmpty && pending.isEmpty && pushes >= 2 &&
      (Machine.step p conf).isNone &&
      [conf.frame 0,conf.frame 1,conf.frame 2,conf.frame 3] == [some 9,some 9,some 255,some 255] do
    throw (IO.userError "incomplete machine evaluation")
  IO.println s!"Machine ran {steps} steps with {pushes} matching calls and peak depth {peak}."
