import HostMixedBoundModels
import Lean.Data.Json

/-! Consume the actual package verifier and the Rust inventory together.
    Look up each claim by its full identifier, including its ordinal.
    Reuse the scheduler's staged Transfer evidence. -/
open Makoto.S1 WindowsContracts
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Ukehi (Inventory Label Claim Line)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Ukehi identifiers " ++ msg))

private def readObserved (raw : String) : Except String Inventory := do
  let doc ← Lean.Json.parse raw
  let bs ← (← doc.getObjVal? "bodies").getArr?
  let gs ← (← doc.getObjVal? "goals").getArr?
  let bodies ← bs.toList.mapM fun j => do
    return (← (← j.getObjVal? "id").getNat?,← (← j.getObjVal? "name").getStr?)
  let goals ← gs.toList.mapM fun j => do
    return Label.mk (← (← j.getObjVal? "kind").getStr?) (← (← j.getObjVal? "item").getStr?)
      (← (← j.getObjVal? "id").getStr?) (← (← j.getObjVal? "class").getStr?)
  return ⟨← (← doc.getObjVal? "name").getStr?,← (← doc.getObjVal? "entry").getNat?,
    ← (← doc.getObjVal? "rules").getNat?,bodies,goals⟩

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

private def equalObligation (g h : Raw.Full.Goal.Obligation) : Decidable (g = h) := by
  cases g
  cases h
  rw [Raw.Full.Goal.Obligation.mk.injEq]
  infer_instance

private def sameClaim : Claim → Claim → Bool
  | .example x,.example y => decide (x = y)
  | .obligation x,.obligation y =>
    letI := equalObligation x y
    decide (x = y)
  | _,_ => false

private def lookups (ls : List Line) (seen : Inventory) (t : Packet) : IO Unit := do
  let published := Discharged.published t
  unless published.length == ls.length && ls.length == seen.goals.length do bad "length"
  for (label,n) in seen.goals.zipIdx do
    let some claim := published[n]? | bad "position absent"
    let [(k,g)] := Discharged.Binding.lookup ls label.id | bad label.id
    unless decide (k = label) && sameClaim g claim do bad "changed label or claim"
    unless (Discharged.Binding.lookup (ls.eraseIdx n) label.id).isEmpty &&
        (Discharged.Binding.lookup ((k,g)::ls) label.id).length == 2 do bad "lookup multiplicity"

def main (paths : List String) : IO Unit := do
  let packages := ["echo","workspace","codec","crypto","divrem","files","fill",
    "gate","ledger","mask","octet","pair","search","tls","transfer"]
  unless paths.length == packages.length do bad "inputs"
  let mut count := 0
  let mut calls := 0
  let mut empty := 0
  for pack in packages do
    let [file] := paths.filter (fun f =>
      (System.FilePath.mk f).fileName == some (pack ++ ".json")) | bad pack
    let path := System.FilePath.mk file
    let some parent := path.parent | bad "parent"
    let bytes := (← IO.FS.readBinFile path).data.toList
    let saved ← IO.ofExcept (readObserved (← IO.FS.readFile (path.withExtension "ukehi")))
    let receipts ← if pack == "transfer" then table (parent / pack) else pure []
    let r := route pack receipts
    let observed := Discharged.Binding.verify bytes r saved
    if pack == "echo" then
      unless observed.isNone do bad "Echo heap"
      continue
    let some (p,t,ls) := observed | bad (pack ++ " release")
    unless p.package == pack do bad "name"
    lookups ls saved t
    let other : Discharged.Binding.Profile :=
      match Discharged.Binding.choose r with | .one => .two | .two => .one
    if (Discharged.Binding.bindLabels p t saved other).isSome then bad "wrong rules"
    count := count + ls.length
    calls := calls + (Discharged.extra t).length
    empty := empty + t.functions.countP (·.2.isEmpty)
  unless count == 614 && calls == 5 && empty == 4 do bad "totals"
  IO.println "Verified 614 unique question lookups and 5 local call laws across 14 Windows releases. Every omitted key disappeared and every duplicate lost uniqueness. Refused all 14 profile reversals and the Echo heap route."
