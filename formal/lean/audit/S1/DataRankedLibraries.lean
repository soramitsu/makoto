import DataRankedBytes

/-! Find candidate ranks for individual definitions in canonical Core.
    Recheck the complete assignment after scheduling. The theorem
    concerns this final check, independently of the search method. -/

open Makoto.S1 Schema Raw Full Goal Ranked
set_option autoImplicit false
set_option maxRecDepth 8192

private def search (p : Program) : Plan := Id.run do
  let mut keys := #[]
  for (f,i) in p.specFns.zipIdx do
    let key := (f.params ++ [0]).find? fun k =>
      scan p ⟨fun j => if j == i then 1 else 0,fun _ => k⟩ i false f.body
    keys := keys.push key
  let mut levels := Array.replicate p.specFns.length 0
  for n in [:p.specFns.length] do
    let mut changed := false
    for (f,i) in p.specFns.zipIdx do
      if keys[i]?.join.isSome && levels[i]?.getD 0 == 0 &&
          says (fun j => j == i || keys[j]?.join.isNone ||
            (levels[j]?.getD 0 > 0 && levels[j]?.getD 0 ≤ n)) f.body then
        levels := levels.setIfInBounds i (n+1)
        changed := true
    unless changed do break
  return ⟨fun i => levels[i]?.getD 0,fun i => keys[i]?.join.getD 0⟩

private def independent (p : Program) (u : Plan) : Array Nat := Id.run do
  let mut chosen := #[]
  for n in [:p.specFns.length] do
    for (f,i) in p.specFns.zipIdx do
      if u.level i == n+1 && says (fun j => i == j || chosen.contains j) f.body then
        chosen := chosen.push i
  return chosen

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected canonical Core files")
  for path in paths do
    let bytes := (← IO.FS.readBinFile path).data.toList
    let some p := Bytes.read 16 (bytes.length+1) bytes |
      throw (IO.userError s!"invalid or noncanonical Core in {path}")
    let u := search p
    let remaining := fun i => u.level i == 0
    unless Residual.check p remaining u do throw (IO.userError s!"invalid plan in {path}")
    let free := independent p u
    unless Independent.check p (fun i => !free.contains i) u do
      throw (IO.userError s!"dependent subset in {path}")
    let mut unresolved := #[]
    let mut recursive := #[]
    for (f,i) in p.specFns.zipIdx do
      let name := s!"{f.name.modName}::{f.name.name}"
      if remaining i then unresolved := unresolved.push name
      else if f.recursive then recursive := recursive.push name
    IO.println s!"{p.package} {p.specFns.length - unresolved.size}/{p.specFns.length} equations solved relative to {unresolved.size} remaining."
    IO.println s!"Independent of the remaining equations {free.size}/{p.specFns.length}."
    IO.println s!"Solved recursions {recursive}"
    IO.println s!"Remaining {unresolved}"
