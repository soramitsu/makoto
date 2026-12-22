import BoxAgreement

/- Executable controls over the exact bytes from each release. -/
open Makoto.S1
open Makoto.S1.CoreVC.Native
open Makoto.S1.CoreVC.Native.OpenLoans
open NativeProof EvidenceReplay

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def zero (r : Receipt) : Option Receipt := do
  let c ← original r.bytes
  let ws := c.weights.map fun row => row.map fun _ => 0
  let bytes ← EvidenceWire.canonical {c with weights := ws}
  guard (bytes != r.bytes && (original bytes).isSome)
  return {r with bytes := bytes}

def main (args : List String) : IO Unit := do
  let dir :: src :: names := args | throw (IO.userError "expected release, prelude and evidence names")
  let root := System.FilePath.mk dir
  let prelude ← octets (System.FilePath.mk src)
  let core ← octets (root / "core.json")
  let manifest ← octets (root / "arith.ofuda")
  let fs ← names.mapM fun (name : String) => do
    return (name,← octets (root / "arith.evidence" / name))
  let pkg : Published.Package := ⟨core,manifest,fs⟩
  let pass := BoxAgreement.check Example.kernel
  unless pass prelude pkg && pass prelude {pkg with files := fs.reverse} do
    throw (IO.userError "checker failed")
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
    if pass prelude edit then throw (IO.userError "accepted package edit")
  if pass (prelude ++ [0]) pkg then throw (IO.userError "accepted changed prelude")
  let some doc := Verify.parse 256 manifest | throw (IO.userError "manifest parse")
  let some header := Published.decode doc | throw (IO.userError "manifest decode")
  let some rs := Published.attach fs header.rows | throw (IO.userError "receipts")
  let some tree := Verify.parse 256 core | throw (IO.userError "Core parse")
  let some p := Schema.decode tree | throw (IO.userError "Core decode")
  let some ds := Linear.interpret p | throw (IO.userError "ownership")
  let some gs := Mutable.generate (ds.map Linear.erase) | throw (IO.userError "regenerate")
  let some ps := Mixed.plans gs rs | throw (IO.userError "candidate plans")
  let replay := OpenLoans.series Example.kernel header.base gs
  unless replay rs ps && rs.length == names.length do throw (IO.userError "series")
  if replay rs.reverse ps || replay rs.tail ps || replay rs ps.tail then
    throw (IO.userError "accepted mismatched series")
  let mut n := 0
  for g in gs, r in rs, plan in ps do
    let some edit := zero r | throw (IO.userError "expected nonzero witness")
    if OpenLoans.one Example.kernel header.base g edit plan then
      throw (IO.userError "accepted zero weights")
    n := n+1
  unless n == names.length do throw (IO.userError "missed receipt")
  IO.println s!"Checked {n} receipts in both file orders. Rejected 10 package edits, 3 sequence edits and {n} zeroed witnesses."
