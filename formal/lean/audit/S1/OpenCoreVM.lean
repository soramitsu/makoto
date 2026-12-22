import OpenCore

/- This runs outside the theorem graph. Read the actual release bytes. -/
open Makoto.S1
open Makoto.S1.CoreVC.Native
open Makoto.S1.CoreVC.Native.OpenCore

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def exercise (p : Schema.Program) (i : Nat) (c : Machine.Config)
    (v : Option Int) : IO Nat := do
  let mut s := c
  for j in [:20000] do
    if s.stack.isEmpty then
      unless result p i s == v do throw (IO.userError "wrong return")
      if v.isNone then
        unless [s.frame 0,s.frame 1,s.frame 2,s.frame 3] == [some 9,some 9,some 255,some 255] do
          throw (IO.userError "wrong final slots")
      return j
    let .ok next := delta p s | throw (IO.userError "unexpected fault")
    s := next
  throw (IO.userError "exercise bound reached")

def main (args : List String) : IO Unit := do
  let dir :: names := args | throw (IO.userError "expected release directory and evidence names")
  let root := System.FilePath.mk dir
  let prelude ← octets (root / "Prelude.lean")
  let core ← octets (root / "core.json")
  let manifest ← octets (root / "arith.ofuda")
  let fs ← names.mapM fun (name : String) => do
    return (name,← octets (root / "arith.evidence" / name))
  let pkg : Published.Package := ⟨core,manifest,fs⟩
  let pass := OpenCore.check (.general 64) Example.kernel
  unless pass prelude pkg && pass prelude {pkg with files := fs.reverse} do
    throw (IO.userError "new checker failed")
  for mode in [Mode.mixed,.structured,.general 32] do
    unless OpenCore.check mode Example.kernel prelude pkg do
      throw (IO.userError "compatibility failed")
  for n in [0,1] do
    if OpenCore.check (.general n) Example.kernel prelude pkg then
      throw (IO.userError "exhausted generator accepted")
  let (key,payload)::(_,other)::rest := fs | throw (IO.userError "expected two receipts")
  let edits : List Published.Package := [
    {pkg with files := fs.tail},
    {pkg with files := fs ++ [(key,payload)]},
    {pkg with files := (key,other) :: fs.tail},
    {pkg with files := (key,payload ++ [0]) :: fs.tail},
    {pkg with files := (key,[]) :: fs.tail},
    {pkg with files := (key,payload)::(key,other)::rest},
    {pkg with core := core ++ [0]},
    {pkg with core := []},
    {pkg with ofuda := manifest.drop 1}]
  for edit in edits do
    if pass prelude edit then throw (IO.userError "accepted edit")
  if pass (prelude ++ [0]) pkg then throw (IO.userError "accepted bad prelude")
  IO.println s!"Replayed {names.length} receipts in both orders. Rejected 10 edits and two exhausted bounds."
  let some tree := Verify.parse 256 core | throw (IO.userError "parse")
  let some p := Schema.decode tree | throw (IO.userError "decode")
  let some i := p.entry | throw (IO.userError "entry")
  let some f := p.fns[i]? | throw (IO.userError "entry position")
  let some raw := f.body | throw (IO.userError "body")
  let n ← exercise p i (OpenCore.start f raw.dropLast []) none
  let some g := p.fns[5]? | throw (IO.userError "missing procedure")
  let some b := CoreVC.body g | throw (IO.userError "missing body")
  let mut total := 0
  for x in [0,1,9,255] do
    total := total + (← exercise p 5 (OpenCore.start g b.stmts [x]) (some x))
  IO.println s!"Ran {n} main steps and {total} procedure steps through the translated operation."
  let .ok d := delta Negative.program Negative.source | throw (IO.userError "lost false check")
  let .error _ := delta Negative.program d | throw (IO.userError "accepted false check")
  let mut count := 0
  for k in [28,40,64,100] do
    let long := Long.program k
    let small := General.regenerate long (General.ranks long 32) 32
    let bound := k+32
    let wide := General.regenerate long (General.ranks long bound) bound
    unless small.isNone && decide (wide = some Example.CheckedMixed.observed.goals) do
      throw (IO.userError "long-body regression")
    let some code := (Long.widened k).body | throw (IO.userError "long body")
    let steps ← exercise long 7 (OpenCore.start (Long.widened k) code.dropLast []) none
    unless steps == 4785 + 2*k do throw (IO.userError "unexpected long trace")
    count := count+1
  IO.println s!"Observed the false assertion fault and {count} longer programs."
