import HostFlowDynamicOfudaReplay

/-! Each receipt directory contains the Ofuda and ordinal certificates.
    Read no observer output or precomputed release metadata. -/
open Makoto.S1 Raw Full HostLive StaticFlow Dynamic Declared
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Split.Plan.Generated
open NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def changed (s needle replacement : String) : IO Bytes := do
  let m := s.replace needle replacement
  if s == m then bad s!"vacuous mutation {needle}"
  return m.toUTF8.data.toList

private def controls (bs file : Bytes) (rows : List Bytes) (h : Ofuda.Header) : IO Unit := do
  let some s := String.fromUTF8? ⟨file.toArray⟩ | bad "unreadable Ofuda"
  let denied := fun bytes raw => (Ofuda.verify bs bytes raw 2 108).isNone
  let edits := [
    ("makoto-linear/4","makoto-linear/3"), ("\"ukehi_rules\":2","\"ukehi_rules\":1"),
    ("\"version\":\"4\"","\"version\":\"3\""), ("linear-elimination/4","linear-elimination/3"),
    ("\"name\":\"gate\"","\"name\":\"late\""), ("\"assumptions\":[]","\"assumptions\":[1]"),
    ("\"axioms\":[]","\"axioms\":[1]"), ("\"depends_on\":[]","\"depends_on\":[1]"),
    ("\"total\":8","\"total\":7"), ("\"proved\":8","\"proved\":7"),
    ("\"open\":0","\"open\":1"), ("\"assumed\":0","\"assumed\":1"),
    ("\"status\":\"proved\"","\"status\":\"pending\""), ("\"bounds\"","\"overflow\""),
    ("main::draw#s6.bounds.1","main::draw#s7.bounds.1"),
    ("\"goal\":\"sha256:f","\"goal\":\"sha256:0"),
    ("\"ofuda\":1","\"ofuda\":1,\"ofuda\":1"), (h.target,"other")]
  for (before,after) in edits do
    unless denied (← changed s before after) rows do bad s!"accepted edit of {before}"
  let base := "\"base\":\"sha256:"
  let some tail := (s.splitOn base)[1]? | bad "missing base"
  let key := (tail.take 1).toString
  unless denied (← changed s (base ++ key) (base ++ if key == "0" then "1" else "0")) rows do
    bad "accepted changed base"
  for raw in [rows.reverse,rows.dropLast,rows ++ [[]],[]::rows.drop 1] do
    unless denied file raw do bad "accepted changed receipts"
  let raw::rest := rows | bad "no receipts"
  let some first := String.fromUTF8? ⟨raw.toArray⟩ | bad "unreadable certificate"
  let old := "main::draw#s6.bounds.1"
  let new := "main::draw#s7.bounds.1"
  let forged ← changed s old new
  let cert ← changed first old new
  let some alt := Ofuda.decode forged | bad "control did not decode"
  unless Ofuda.headers alt (cert::rest) && denied forged (cert::rest) do
    bad "failed consistent identifier substitution control"
  unless denied (file ++ [10]) rows do bad "accepted trailing bytes"
  IO.println "Gate refused 19 metadata changes, four row changes, a joint identifier edit and a trailing byte."

private def direct (receipts name : String) (bs : Bytes) (n claims laws : Nat) : IO Unit := do
  let dir := System.FilePath.mk receipts / name
  let file := (← IO.FS.readBinFile (dir / "ofuda")).data.toList
  let count := ((← dir.readDir).filter fun item => item.fileName.endsWith ".cert").size
  let mut rs := []
  for i in [:count] do
    rs := (← IO.FS.readBinFile (dir / s!"{i}.cert")).data.toList :: rs
  let rows := rs.reverse
  let some (p,t,ids,h,ls) := Ofuda.verify bs file rows 2 108 | bad s!"failed {name}"
  unless p.package == name && h.package == name && n == (bodies p).length && t.functions.length == n &&
      (published t).length == claims && ls.length == claims && count == claims &&
      h.entries.length == claims && (extra t).length == laws &&
      ids == (if name == "echo" then [10] else []) do bad s!"changed coverage for {name}"
  if name == "gate" then controls bs file rows h
  IO.println s!"{name} {h.target} {h.profile} checked {n} bodies, {claims} claims and {laws} laws, tasks {ids}"
  (← IO.getStdout).flush

private def fixtures : List (String × Nat × Nat × Nat) := [
  ("gate",4,8,0), ("codec",6,52,1), ("divrem",6,42,0), ("fill",5,54,0), ("ledger",4,77,2),
  ("mask",3,11,2), ("octet",2,11,0), ("pair",2,20,0), ("search",6,53,0), ("transfer",5,28,0),
  ("workspace",3,80,0), ("crypto",4,43,0), ("files",3,16,0), ("tls",5,119,0), ("echo",16,233,0)]

def main (args : List String) : IO Unit := do
  let inputs::opts := args | bad "inputs [--only package] receipt directories..."
  let (chosen,roots) ← match opts with
    | "--only"::name::roots => pure (fixtures.filter (fun f => f.1 == name),roots)
    | ["--only"] => bad "missing package name"
    | roots => pure (fixtures,roots)
  if chosen.isEmpty || roots.isEmpty then bad "unknown package or missing receipt directory"
  let mut bodyTotal := 0
  let mut claimTotal := 0
  let mut lawTotal := 0
  for (name,bodyCount,rowCount,internalCount) in chosen do
    let bs := (← IO.FS.readBinFile (inputs ++ "/" ++ name ++ ".json")).data.toList
    for root in roots do direct root name bs bodyCount rowCount internalCount
    bodyTotal := bodyTotal + bodyCount
    claimTotal := claimTotal + rowCount
    lawTotal := lawTotal + internalCount
  if chosen.length == fixtures.length then
    unless bodyTotal == 74 && claimTotal == 847 && lawTotal == 5 do bad "unexpected totals"
  IO.println s!"Checked {bodyTotal} bodies, {claimTotal} claims and {lawTotal} laws, replayed {claimTotal * roots.length} witnesses."
