import CoreVCNativeRelease
open Makoto.S1.CoreVC.Native NativeProof
open Example Example.Verified

def main : IO Unit := do
  let run := Published.check kernel
  unless run pkg do throw (IO.userError "refused package")
  unless run {pkg with files := files.reverse} do throw (IO.userError "file order mattered")
  let first :: second :: tail := files | throw (IO.userError "missing receipts")
  let row :: _ := header.rows | throw (IO.userError "missing obligations")
  let source := String.ofList (manifest.map fun b => Char.ofNat b.toNat)
  let zero := "sha256:" ++ String.ofList (List.replicate 64 '0')
  let divergence := "\"par" ++ "tial\":"
  let edits : List (String × String × String) := [
    ("ledger schema","\"ofuda\":1","\"ofuda\":2"),
    ("duplicate key","\"ofuda\":1","\"ofuda\":1,\"ofuda\":1"),
    ("unknown field","\"ofuda\":1","\"ofuda\":1,\"other\":1"),
    ("ledger stage","\"S0\"","\"S1\""),
    ("edition","\"edition\":\"2027\"","\"edition\":\"2028\""),
    ("assumptions","\"assumptions\":[]","\"assumptions\":[1]"),
    ("unproved functions",divergence ++ "[]",divergence ++ "[1]"),
    ("intrinsics","\"intrinsics\":[]","\"intrinsics\":[1]"),
    ("definition identity","\"definitions\":\"sha256:","\"definitions\":\"sha256:0"),
    ("profile","makoto-linear/4","makoto-linear/3"),
    ("generation","\"ukehi_rules\":2","\"ukehi_rules\":3"),
    ("kernel version","\"version\":\"4\"","\"version\":\"3\""),
    ("open summary","\"open\":0","\"open\":1"),
    ("assumed summary","\"assumed\":0","\"assumed\":1"),
    ("proved summary","\"proved\":","\"proved\":1"),
    ("total summary","\"total\":","\"total\":1"),
    ("status","\"status\":\"proved\"","\"status\":\"open\""),
    ("dependency","\"depends_on\":[]","\"depends_on\":[1]"),
    ("unproved premise","\"axioms\":[]","\"axioms\":[1]"),
    ("obligation ID",row.id,"unknown"),
    ("obligation class","\"class\":\"" ++ row.kind ++ "\"","\"class\":\"unknown\""),
    ("base",EvidenceDigest.spelling header.base,zero),
    ("goal digest",EvidenceDigest.spelling row.goal,zero),
    ("file digest","sha256:" ++ row.file,zero)]
  for (name,fromText,toText) in edits do
    let changed := source.replace fromText toText
    if changed == source then throw (IO.userError ("no change for " ++ name))
    if run {pkg with ofuda := changed.toUTF8.data.toList} then
      throw (IO.userError ("accepted " ++ name))
  let changes : List (String × Published.Package) := [
    ("trailing space", {pkg with ofuda := manifest ++ [32]}),
    ("missing final byte", {pkg with ofuda := manifest.dropLast}),
    ("changed Core", {pkg with core := octets ++ [32]}),
    ("missing evidence", {pkg with files := second :: tail}),
    ("extra evidence", {pkg with files := ("extra",first.2) :: files}),
    ("wrong name", {pkg with files := ("other",first.2) :: second :: tail}),
    ("duplicate name", {pkg with files := first :: (first.1,second.2) :: tail}),
    ("swapped bytes", {pkg with files := (first.1,second.2) :: (second.1,first.2) :: tail}),
    ("trailing evidence", {pkg with files := (first.1,first.2 ++ [32]) :: second :: tail})]
  for (name,x) in changes do
    if run x then throw (IO.userError ("accepted " ++ name))
  IO.println s!"Accepted {manifest.length} Ofuda bytes and {files.length} named files in both orders. Rejected {edits.length + changes.length} changes."
