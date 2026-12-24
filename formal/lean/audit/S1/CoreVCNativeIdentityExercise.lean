import CoreVCNativeIdentified
open Makoto.S1.CoreVC.Native NativeProof
open Example Example.Verified SHA256

/-- Compare to an independently computed hashlib digest of 257 consecutive
digests, including every residue modulo the block size. -/
private def vectors : Bool :=
  let data := (List.range 257).map fun n => (List.range n).map fun i => (37*i+n).toUInt8
  match data.mapM SHA256.digest with
  | none => false
  | some answers => SHA256.digest answers.flatten == some
      [231,69,113,114,145,221,246,0,163,239,170,110,252,132,222,77,
        143,166,166,32,34,243,233,49,125,239,55,150,29,116,2,187]

def main : IO Unit := do
  unless vectors do throw (IO.userError "digest vector mismatch")
  let run := Identity.check kernel preludeBytes
  unless run pkg do throw (IO.userError "refused authenticated release")
  unless run {pkg with files := files.reverse} do throw (IO.userError "file order mattered")
  unless tagged "ofuda" manifest == some ledgerId do throw (IO.userError "ledger digest")
  let row :: _ := header.rows | throw (IO.userError "missing row")
  let (_,statement) :: _ := originalStatements | throw (IO.userError "missing statement")
  let source := String.ofList (manifest.map fun b => Char.ofNat b.toNat)
  let zero := String.ofList (List.replicate 64 '0')
  let zeroDigest := "sha256:" ++ zero
  let rename := files.map fun (k,bs) => (if k == row.file then zero else k,bs)
  let edits : List (String × String × Published.Files) := [
    ("Core identity", EvidenceDigest.spelling header.core, files),
    ("build identity", EvidenceDigest.spelling refs.build, files),
    ("prelude identity", EvidenceDigest.spelling refs.prelude, files),
    ("same payload under a different key", "sha256:" ++ row.file, rename)]
  for (name,needle,fs) in edits do
    let bytes := (source.replace needle zeroDigest).toUTF8.data.toList
    let altered := {pkg with ofuda := bytes,files := fs}
    unless Published.check kernel altered do throw (IO.userError ("earlier refusal for " ++ name))
    if run altered then throw (IO.userError ("accepted " ++ name))
  if Identity.check kernel (preludeBytes ++ [32]) pkg then throw (IO.userError "accepted prelude suffix")
  let changedGoal := Identity.goalPayload refs (statement ++ " ")
  let reversed := Identity.basePayload refs header.rows.reverse
  let checks := [
    ("goal spelling", tagged "goal" changedGoal == some row.goal),
    ("base sequence", tagged "base" reversed == some header.base),
    ("Core domain", tagged "source" pkg.core == some header.core),
    ("Ofuda suffix", tagged "ofuda" (manifest ++ [32]) == some ledgerId)]
  for (name,wrong) in checks do
    if wrong then throw (IO.userError ("accepted " ++ name))
  let bytes := (originalStatements.map fun pair => (Identity.utf8 pair.2).length).sum
  let goals := (originalStatements.map fun pair => (Identity.goalPayload refs pair.2).length).sum
  IO.println s!"Matched {bytes} statement bytes, {goals} goal payload bytes, {baseBytes.length} base bytes and 257 vectors. Rejected five package edits and four digest edits."
