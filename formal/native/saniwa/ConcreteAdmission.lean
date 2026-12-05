import Saniwa.Admission
import Lean.Util.Path

open Lean Saniwa

private def strings (plan : Json) (key : String) : IO (List String) := do
  let values ← IO.ofExcept <| (← IO.ofExcept (plan.getObjVal? key)).getArr?
  return (← values.mapM (fun v => IO.ofExcept v.getStr?)).toList

private def field (row : Json) (key : String) : IO String := do
  IO.ofExcept <| (← IO.ofExcept (row.getObjVal? key)).getStr?

/-- Only the A2 object comes from the proof supplier. The target verifier creates the plan
    and the immutable import directory from authenticated sources and object identities. -/
def main (args : List String) : IO UInt32 := do
  let [kernel, directory, manifest, label, index, evidence] := args | throw <| IO.userError "expected concrete replay inputs"
  let some k := index.toNat? | throw <| IO.userError "invalid goal number"
  let plan ← IO.ofExcept <| Json.parse (← IO.FS.readFile manifest)
  let allowed ← strings plan "modules"
  let forbidden ← strings plan "forbidden"
  let goals ← IO.ofExcept <| (← IO.ofExcept (plan.getObjVal? "goals")).getArr?
  unless k > 0 && k ≤ goals.size && index == toString k && !forbidden.isEmpty do
    throw <| IO.userError "unknown concrete obligation or missing endpoint exclusions"
  let mut labels : List String := []
  let mut ids : List String := []
  for i in [:goals.size] do
    let goal := goals[i]!
    let name ← field goal "name"
    let id ← field goal "id"
    let ordinal ← IO.ofExcept <| (← IO.ofExcept (goal.getObjVal? "ordinal")).getNat?
    unless ordinal == i+1 && !labels.contains name && !ids.contains id do
      throw <| IO.userError "duplicate or misordered concrete goals"
    labels := name :: labels
    ids := id :: ids
  let selected := goals[k-1]!
  unless (← field selected "name") == label do throw <| IO.userError "concrete label and ordinal differ"
  searchPathRef.set [kernel, directory]
  let env ← importModules #[{module := `MakotoPkg.Goals}] {} (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let actual := env.allImportedModuleNames.filter fun n => ![ `Init, `Std, `Lean ].any (·.isPrefixOf n)
  unless ((actual.map toString).qsort (· < ·)).toList == allowed.mergeSort do
    throw <| IO.userError "different concrete verifier imports"
  for symbol in "MakotoEvidence.ev" :: forbidden do
    if env.toKernelEnv.find? symbol.toName |>.isSome then throw <| IO.userError "producer theorem in replay base"
  if env.constants.fold (fun found n _ => found || (`_saniwa).isPrefixOf n) false then
    throw <| IO.userError "reserved name in replay base"
  let expectedNames := (List.range goals.size).map fun n => Saniwa.goalName (n+1)
  for n in expectedNames do
    unless Saniwa.goalShape env n && env.getModuleIdxFor? n == env.getModuleIdx? `MakotoPkg.Goals do
      throw <| IO.userError "invalid closed concrete goal"
  let otherGoal := env.constants.fold (fun found n _ => found || match n with
    | .str parent last => parent == `MakotoPkg.Goals && last.startsWith "G" &&
        (last.drop 1).toString.toNat?.isSome && !expectedNames.contains n
    | _ => false) false
  if otherGoal then throw <| IO.userError "unexpected additional concrete goal"
  let .ok raw := Json.parse (← IO.FS.readFile evidence) | throw <| IO.userError "invalid A2 JSON"
  let .ok payload := Saniwa.decode raw (← field plan "base") (← field selected "id") (← field selected "digest")
    | throw <| IO.userError "A2 identity or structure rejected"
  let verdict ← Saniwa.replay env k payload
  IO.println verdict.json.compress
  return match verdict with | .accepted _ => 0 | _ => 1
