import WindowsContracts

/-! A route is only a hint. Use the program returned by the checker
    to count bodies. Reject altered bytes and a changed receipt table. -/
open Makoto.S1 WindowsContracts
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (message : String) : IO α := throw (IO.userError message)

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

def main (paths : List String) : IO Unit := do
  let [folder,name] := paths | bad "expected input folder and route"
  let dir : System.FilePath := folder
  let bytes := (← IO.FS.readBinFile (dir / "core.json")).data.toList
  let rows ← table dir
  let route := match name with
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
  let some p := verify bytes route | IO.println s!"refused {name}"
  if (verify (bytes ++ [0]) route).isSome then bad "trailing byte accepted"
  match route with
  | .scalar _ =>
    let some i := rows.findIdx? (fun row => !row.isEmpty) | bad "no function receipts"
    if (verify bytes (.scalar (rows.set i []))).isSome then bad "removed receipts accepted"
  | _ => pure ()
  let count := (p.fns.filter (fun f => f.body.isSome)).length
  IO.println s!"checked {name} {count}"
