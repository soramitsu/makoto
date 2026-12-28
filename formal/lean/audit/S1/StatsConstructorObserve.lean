import StatsConstructorVerdict
import StatsConstructorPrinter
import Lean.Data.Json

/-! Compare the proof language's formulas using the maintainer printer.
    Only the site/class header comes from the refinement extension, which
    has one question per (site, kind). Every body has an explicit row. -/
open Makoto.S1 Schema Raw Full StatsConstructor
open Lean (Json toJson)
set_option autoImplicit false

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def printed (p : Program) (f : Func) (q : Question) : IO String := do
  let [row] := realGoalRows p f [q.goal] | fail "printer"
  let some site := q.goal.site | fail "missing site"
  let old := match q.goal.cls with
    | .assertion => "assert"
    | .postcondition => "postcondition"
    | _ => "?"
  let head := s!"#s{site}.{old}.1 "
  unless row.startsWith head && !row.contains '?' do fail "invalid printed question"
  match q.kind with
  | .postcondition => return row
  | .refinement => return s!"#s{site}.refinement.1 " ++ (row.drop head.length).toString

private def observe (p : Program) (f : Func) (fid : Nat) : IO Json := do
  let mut valid := Json.null
  let mut lines := Json.null
  if let some c := plan p f then
    let .success out := Calls.enter p fid [] budget 3 | fail "body did not run"
    unless out.value == c.result do fail "unexpected constructor value"
    let semantic := StatsRefinement.accepts p c.refined out.value &&
      f.ensures.all (fun e => satisfied out.value e == some true)
    unless verdict p f == some semantic do fail "unexpected verdict"
    valid := toJson semantic
    lines := toJson (← c.questions.mapM (printed p f))
  return Json.mkObj [("id",toJson fid),("name",toJson s!"{f.name.modName}::{f.name.name}"),
    ("goals",lines),("valid",valid)]

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then fail "expected canonical Core files"
  for path in paths do
    let some p := statsFixture (← IO.FS.readBinFile path).data.toList | fail path
    let mut bodies := #[]
    for (f,fid) in p.fns.zipIdx do
      if f.body.isSome then bodies := bodies.push (← observe p f fid)
    IO.println (Json.mkObj [("name",toJson p.package),("entry",toJson p.entry),
      ("bodies",toJson bodies)]).compress
