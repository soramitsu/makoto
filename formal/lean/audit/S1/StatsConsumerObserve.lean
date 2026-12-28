import StatsConsumerPackage
import StatsConstructorPrinter
import Lean.Data.Json

/-! Distinguish a recognized prefix and a successful constructor decision
    from a generated consumer body. No observed row is a certificate. -/
open Makoto.S1 Schema Raw Full Goal.Package.Consumer
open Lean (Json toJson)
set_option autoImplicit false

private def observe (p : Program) (i : Nat) (f : Func) : Json :=
  let info := [("id",toJson i),("name",toJson s!"{f.name.modName}::{f.name.name}")]
  match inspect p f with
  | none => Json.mkObj info
  | some h => Json.mkObj (info ++ [
    ("callee",toJson h.index),("call",toJson h.callSite),("bind",toJson h.bindSite),
    ("remaining",toJson h.rest.length),
    ("valid",toJson (StatsConstructor.verdict p h.target)),
    ("read",toJson (viewpoint h).isSome),("generated",toJson (generate p f).isSome)])

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected Core files")
  for path in paths do
    let some p := statsFixture (← IO.FS.readBinFile path).data.toList | throw (IO.userError path)
    let mut bodies := #[]
    for (f,i) in p.fns.zipIdx do
      if f.body.isSome then bodies := bodies.push (observe p i f)
    IO.println (Json.mkObj [("name",toJson p.package),("bodies",toJson bodies)]).compress
