import HostSearchRelease

/-! Probe the canonical packet and force failures in the order predicate,
    example signs, obligation formulas, selected premises and binder types. -/
open Makoto.S1 Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

private def edits (g : Obligation) (r : Search.Rule) : IO Unit := do
  require (Search.check r g) "original row"
  require (!(Search.check r {g with claim := .prop false})) "changed claim"
  for h in r.hyps do
    let less := g.hyps.filter fun t => decide (t ≠ h)
    require (!(Search.check r {g with hyps := less})) "removed premise"
  for t in r.vars do
    let less := g.binders.filter fun x => decide ((x.id,x.ty) ≠ t)
    require (!(Search.check r {g with binders := less})) "removed carrier"

def main (paths : List String) : IO Unit := do
  let [file] := paths | throw (IO.userError "expected search/core.json")
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := HostReserve.VC.Package.Search.complete bs | throw (IO.userError "search packet")
  require (HostReserve.VC.Package.Search.complete (bs ++ [32])).isNone "noncanonical Core"
  let [s] := p.specFns | throw (IO.userError "one definition")
  let wrong := {s with body := {s.body with kind := .Bool true}}
  require (!(Search.recognized {p with specFns := [wrong]})) "vacuous order predicate"
  require (!(Search.recognized {p with specFns := [{s with params := [1]}]})) "wrong parameter"
  require (!(Search.recognized {p with specFns := []})) "missing definition"
  require (!(Search.examples {p with examples := p.examples.reverse})) "example order"
  let mut qs := 0
  for (e,i) in p.examples.zipIdx do
    let some goals := ExampleGoals.questions p e | throw (IO.userError "example")
    qs := qs + goals.length
    let changed := p.examples.set i {e with positive := !e.positive}
    require (!(Search.examples {p with examples := changed})) "example polarity"
  require (p.examples.length == 5 && qs == 15) "example count"
  let some spec := SpecQuestions.goals p 0 | throw (IO.userError "specification")
  require (spec.length == 2) "specification count"
  for (q,r) in spec.zip Search.specRows do edits q.obligation r
  let mut sizes := []
  let mut hyps := 0
  let mut carriers := 0
  for (f,rs) in p.fns.zip Search.rows do
    let some gs := (if f.body.isSome then goals p f else some []) | throw (IO.userError "row")
    sizes := sizes ++ [gs.length]
    require (gs.length == rs.length) "row length"
    for (g,r) in gs.zip rs do
      edits g r
      hyps := hyps + r.hyps.length
      carriers := carriers + r.vars.length
  require (hyps == 213 && carriers == 5) "required premises and carriers"
  require (sizes == [0,0,0,0,0,1,7,2,2,2,22]) "body rows"
  require (!(Search.table p Search.rows.dropLast)) "missing function"
  require (!(Search.table p Search.rows.reverse)) "wrong function order"
  IO.println "Search checked 36 body goals, 2 specification goals and 15 example questions."
  IO.println s!"Rejected 38 claim edits, {hyps} body premise removals, {carriers} carrier removals and 12 package edits."
