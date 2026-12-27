import HostSendLoop
import HostReadyInputs

/-! Check the actual Echo loop and reject other operations, missing
    measures, lexicographic extensions and non-usize local types. -/
open Makoto.S1 Schema Raw Full HostLive.StaticFlow HostLive.Samples HostLive.StaticFlow.Wrapper
set_option autoImplicit false
set_option maxRecDepth 8192

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless SendRows.loopBytes bs 5 SendRows.echo do failCase "loop certificate"
  if SendRows.loopBytes (bs ++ [32]) 5 SendRows.echo then failCase "trailing byte"
  let some p := WindowRows.decode bs | failCase "decode"
  let some f := p.fns[5]? | failCase "missing sender"
  let some code := f.body | failCase "missing body"
  let some (Schema.Stmt.mk (.While _ _ invs [m] _ _) 1 _) := code[1]? | failCase "missing loop"
  unless f.name.name == "send_all" && f.name.modName == "main" && !f.mayDiverge &&
      invs.length == 4 && diffMeasure f [m] do failCase "missing finite rank"
  let some (checkedBody,rows) := Repeat.questions p 5 | failCase "checked shape"
  unless Repeat.duration checkedBody == 16 * (2^64+1) + 3 && rows.length == 23 do
    failCase "changed loop cost or obligations"
  for q in [{f with mayDiverge := true}, {f with body := some (code.take 2)}] do
    if SendRows.acceptsLoop {p with fns := p.fns.set 5 q} 5 SendRows.echo then
      failCase "changed termination or return"
  let .Binary .Sub x y := m.kind | failCase "different measure"
  let .Lift a := x.kind | failCase "left lift"
  let .Lift b := y.kind | failCase "right lift"
  let .Local 2 := a.kind | failCase "left local"
  let .Local 4 := b.kind | failCase "right local"
  if diffMeasure f [] || diffMeasure f [m,m] ||
      diffMeasure f [{m with kind := .Binary .Add x y}] then failCase "measure edit"
  for (i : Nat) in [2,4] do
    let some d := f.locals[i]? | failCase "missing local"
    if diffMeasure {f with locals := f.locals.set i {d with ty := .Int .U64}} [m] then
      failCase "wrong local type"
  IO.println "Echo send_all, 4 invariants, 1 bounded measure, 5 rank edits and 3 loop certificate changes rejected"
