import HostMixedQueries

/-! Replay the checked prefix on the decoded listener. Change the
    parent slot, handle types, result slots and chosen denial answers.
    A failed alternative check must keep the full original run. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root inputsAt grant)
open Coverage.Transcript.Startup
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo allocation queries " ++ msg))

private def inspectTable (p : Schema.Program) : IO Unit := do
  unless Offset.Answers.inspect p do bad "declarations"
  let some f := p.fns[10]? | bad "caller"
  if Offset.Answers.inspect {p with fns := p.fns.set 1 f} then bad "duplicate caller"
  for (j,ty) in [(8,Schema.Ty.Mutex (.Refined 3)),(9,.Option (.Shared (.Atomic (.Int .U64)))),
      (13,.Mutex (.Refined 2)),(14,.Option (.Shared (.Mutex (.Refined 2))))] do
    let some d := f.locals[j]? | bad "local"
    let changed := {f with locals := f.locals.set j {d with ty}}
    if Offset.Answers.inspect {p with fns := p.fns.set 10 changed} then bad s!"local {j}"

private def probe (p : Schema.Program) (n : Nat) : IO Unit := do
  let req := HostReserve.VC.actual (Coverage.Transcript.Startup.input 0 32 n) grant (inputsAt 1)
  let .handoff q := Entry.Dispatch.start p req | bad "missing handoff"
  let rest := Clock.renew p req 64 32 root.budget
  let span := Offset.Answers.length p req.budget grant rest q 7
  unless span == 7 do bad s!"scan stopped at {n}"
  let m := Constructor.machine p req.budget grant rest
  let .running t := Offset.advance m span (Clock.pool q) q | bad "prefix"
  let some (.live 10 v) := t.tasks.read 1 | bad "parent"
  unless v.ctrl.ticks == 57 && (v.aux 8).isNone && (v.aux 13).isNone do bad "live handle"
  let .spawn 14 _ _ := m.dispatch v | bad "hid spawn decision"
  for i in [0,1] do
    let altered := Offset.Answers.length p req.budget (fun j => i != j) rest q 7
    let expected := if n ≤ 29 + 5*i then 7 else 0
    unless altered == expected do bad s!"cut at {n} after flipping {i}"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_) := Entry.Transcript.listen bs 1 | bad "source transcript"
  inspectTable p
  for n in [29,30,34,35,128] do probe p n
  IO.println ("Echo rejected 5 allocation layout changes. Cut 5 reference and 4 delegated " ++
    "prefixes at the first spawn, preserving 6 full runs on failed checks.")
