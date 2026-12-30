import HostTaskCoverageWindows

/-! Check all 15 Windows inputs, including declaration counts and receipts.
    Echo must remain outside the ordinary proof. -/
open Makoto.S1 WindowsContracts Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (message : String) : IO α :=
  throw (IO.userError ("Windows coverage " ++ message))

private def table (dir : System.FilePath) : IO (List (List Raw.Full.Goal.Cert.Bytes)) := do
  if !(← (dir / "counts").pathExists) then return []
  let mut rows := []
  for (line,i) in (← IO.FS.lines (dir / "counts")).toList.zipIdx do
    let some count := line.toNat? | bad "invalid count"
    let mut row := []
    for j in [:count] do
      row := row ++ [(← IO.FS.readBinFile (dir / s!"{i}.{j}.cert")).data.toList]
    rows := rows ++ [row]
  return rows


private def route (name : String) (rows : List (List Raw.Full.Goal.Cert.Bytes)) : Route :=
  match name with
    | "gate" => Route.gate
    | "files" => .files
    | "tls" => .tls
    | "crypto" => .crypto
    | "pair" => .arrays Raw.Full.Goal.PairRows.rows
    | "fill" => .arrays Raw.Full.Goal.ArrayRecipe.Fill.rows
    | "mask" => .defined .mask
    | "workspace" => .defined .workspace
    | "search" => .defined .search
    | "ledger" => .defined .ledger
    | "codec" => .defined .codec
    | "divrem" => .defined .divrem
    | "echo" => .heap
    | "octet" => .octet
    | _ => .scalar rows

def main (paths : List String) : IO Unit := do
  let packages := [("echo",16),("workspace",3),("codec",6),("crypto",4),("divrem",6),
    ("files",3),("fill",5),("gate",4),("ledger",4),("mask",3),("octet",2),("pair",2),
    ("search",6),("tls",5),("transfer",5)]
  unless paths.length == packages.length do bad "inventory"
  let mut bodies := 0
  let mut specs := 0
  let mut lemmas := 0
  let mut examples := 0
  let mut savedLaw := none
  let mut spec := none
  for (name,count) in packages do
    let [file] := paths.filter (fun f =>
      (System.FilePath.mk f).fileName == some (name ++ ".json")) | bad name
    let bs := (← IO.FS.readBinFile file).data.toList
    let some parent := (System.FilePath.mk file).parent | bad "parent"
    let rows ← if name == "transfer" then table (parent / name) else pure []
    let r := route name rows
    let checked := Coverage.release bs r
    if name == "echo" then
      let some p := HostLive.StaticFlow.WindowRows.decode bs | bad "Echo decode"
      unless p.package == name && checked.isNone do bad "Echo"
      continue
    let some p := checked | bad name
    let n := (p.fns.filter (·.body.isSome)).length
    unless p.package == name && n == count do bad (name ++ " bodies")
    bodies := bodies + n
    specs := specs + p.specFns.length
    lemmas := lemmas + p.lemmas.length
    examples := examples + p.examples.length
    if name == "codec" then
      savedLaw := p.lemmas.head?
      spec := p.specFns.head?
    if name == "crypto" || name == "transfer" then
      let some law := savedLaw | bad "lemma"
      if Coverage.supplements {p with lemmas := [law]} r then bad "extra lemma"
    if name == "transfer" then
      let some extra := spec | bad "spec"
      if Coverage.supplements {p with specFns := [extra]} r then bad "extra spec"
      let some i := rows.findIdx? (fun row => !row.isEmpty) | bad "receipts"
      unless rows.flatten.length == 20 do bad "receipt count"
      if (Coverage.release bs (.scalar (rows.set i []))).isSome then bad "missing row"
      if (Coverage.release (bs ++ [0]) r).isSome then bad "changed packet"
  unless bodies == 58 && specs == 14 && lemmas == 5 && examples == 61 do
    bad s!"{bodies} bodies, {specs} specs, {lemmas} lemmas, {examples} examples"
  IO.println "Windows mixed contracts checked 58 bodies, 14 specs, 5 lemmas and 61 examples across 14 packages. Refused Echo, 3 added declarations, a changed packet and a missing row."
