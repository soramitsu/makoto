import DataScalarReplay
import StatsConstructorPrinter
import Lean.Data.Json

open Makoto.S1 Schema Raw Full Goal
open Lean (Json toJson)

def main (paths : List String) : IO Unit := do
  for path in paths do
    let some p := statsFixture (← IO.FS.readBinFile path).data.toList | throw (IO.userError path)
    let mut rows := #[]
    for (f,i) in p.fns.zipIdx do
      if f.body.isSome then
        let mut made := Json.null
        if ScalarReplay.checked p f then
          let some gs := goals p f | throw (IO.userError "missing goals")
          made := toJson (realGoalRows p f gs)
        rows := rows.push (Json.mkObj [("id",toJson i),("name",toJson s!"{f.name.modName}::{f.name.name}"),
          ("goals",made)])
    IO.println (Json.mkObj [("name",toJson p.package),("entry", toJson p.entry),("bodies",toJson rows)]).compress
